# 読み取りメソッドの型と enum の値

[プロジェクト概要](../../README.ja.md)

## 復元した属性の型とメソッドの引数型を比べる

`lake build` を実行し、比較用の gem をインストールしておきます。
ここでは、サンプルの注文モデルについて保存した属性情報と、生成された RBS の該当部分、String を 1 つ受け取るメソッドを使います。

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/reader.rb Order#status ProductCode#describe \
  test/reader/facts.json test/reader/order.rbs test/reader/consumer.rbs
bundle exec ruby script/reader.rb Order#note ProductCode#describe \
  test/reader/facts.json test/reader/order.rbs test/reader/consumer.rbs
```

`Order#status` の型は `"pending" | "paid" | "shipped"` です。
どの値も String に渡せます。
一方の `Order#note` は `nil` を返し得るため、2 番目のコマンドの終了コードは 1 です。
`reader_to_parameter` に `"included":false,"counterexample":null` と表示されます。
包含が成立するときは `counterexample` 自体がありません。

| 判定 | 終了コード | 意味 |
| --- | --- | --- |
| `compatible` | 0 | 属性情報と生成した型が表す値の集合が一致し、その全体を引数として渡せる |
| `reader_mismatch` | 1 | 属性情報と生成した型が食い違う。両方向の包含判定で違いを確認できる |
| `incompatible` | 1 | 値の集合は一致するが、反例として示した値を引数に渡せない |
| `unsupported` | 2 | 入力から必要な情報を取り出せず、包含関係は未判定 |

戻り値を必須キー 1 つのレコードで表現します。
`nil` は値として扱い、キーがない場合は戻り値として扱いません。
[Reader.checkSpec_iff](../../Rbs/Reader.lean) は、3 回の包含判定がすべて成立することと、属性情報と生成した型の値域が等しく、その全体を引数に渡せることが同値だと証明します。
値域が等しい場合、`Reader.rejected_consumer` は、最初の反例が両方の値域に属し、引数型に属さないことを証明します。

### 読み取りの前提

- 形式 10 または 17 の属性情報からモデルと永続化対象の属性を名前で一意に選びます。
  `reads` を型として解釈し、`null` が真なら `nil` を加えます。
  読み取り型の欠落、JSON キーの重複、仮想属性との衝突はエラーです。
  書き込み型や無関係なメタデータは検証しません。
- クラスとインターフェースは入れ子にせず、一度だけ宣言します。
  モデルが最後に include する `::Model::_Record` の引数なしのインスタンスメソッドを調べます。
  受け取る側は必須位置引数が 1 つで、クラスに直接宣言されたメソッドです。
  オーバーロード、対象名を定義する別名、private 節、prepend、ディレクティブには対応していません。
  外部の祖先やそれ以前の include が契約を変えず、String と Integer は組み込みクラスを指すと仮定します。
- 対象は整数と文字列、それらのリテラル、和型、そしてこれらに `nil` を加えた型です。
  `untyped` や情報の欠落、アプリケーション固有のクラスから型を推測しません。

結果には `scope` として `saved_read_domains_only` を、照合した 3 ファイルの識別には SHA-256 を記録します。
構文解析、情報の抽出、呼び出し箇所との対応、属性情報そのものの正しさは Lean の証明の範囲外です。
`reader.rb` は対象のアプリケーションを起動しません。

`bundle exec ruby test/reader/check.rb` で動作例を再検査できます。
`bundle exec ruby test/reader/coverage.rb SHOP_ROOT` では、6 モデルを含むサンプルの `.railscan/facts.json` と `sig/railscan/` を読み、各属性を同じ引数型と比較します。
これは検査できる範囲を測るもので、実際の呼び出しの存在は確認しません。

## 実測した値を調べる

JSON オブジェクトの `reader` に検査対象と同じ読み取りメソッド名を指定し、`observations` に 1 件以上の観測値を渡します。
各項目には、空でない一意の文字列 `id` と、整数、文字列、`null` のいずれかを値とする `value` が必要です。

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/observe_reader.rb Order#status ProductCode#describe \
  test/reader/facts.json test/reader/order.rbs test/reader/consumer.rbs \
  test/reader/observations.json
```

この例では、静的な比較結果 `static.status` は `compatible` ですが、コマンドの終了コードは 1 です。
`"paid"` は 3 つの検査すべてに通り、観測した nil はどれも `facts`、`generated`、`parameter` のすべてで拒否されます。
一方、nil を許す備考欄の値を同じ引数に渡すと、nil を拒否するのは `parameter` だけです。
この場合、静的な比較に失敗しても、観測値が文字列だけなら実測値の検査には通ります。

結果には `static` の全内容、入力のダイジェスト `observations_sha256`、各観測値の `ok` と `failed` が含まれます。
各観測値について、属性情報、生成された型、引数型のどれがその値を受け入れないかを `failed` に表示します。
実測値がすべて通ると `observed_acceptance` で終了コードは 0、拒否された値があると `observed_rejection` で 1、入力を扱えなければ `unsupported` で 2 です。
配列が空の場合や、ID の重複、`value` の欠落、未対応の型がある場合は、部分的な判定も返しません。
名前とダイジェストで入力を識別できますが、収集方法や出所の正しさは検証しません。

アダプターは `rbs-check --observe` に観測値ごとに JSON を 1 行ずつ渡します。
各行には `id`、`value` と、必須フィールドとして表した `facts`、`generated`、`parameter` が含まれます。
[Reader.rejection_iff](../../Rbs/Reader.lean) はどの条件が値を拒否するかを厳密に示します。
`Reader.compatible_observation_iff` は、静的な比較に成功した場合、3 つの条件をすべて満たすことと保存された属性情報がその値を許すことが同値だと証明します。

[サンプルを Rails で再現する手順](../../READER_DEMO.md)では、NOT NULL の列に列挙外の文字列が保存されていると、再読込した注文でも `status` が `nil` になる例を示します。
`tydy` による変換の前後で同じ例外が発生し、変換が振る舞いを保存しても、元からあるエラーは残ります。
有限個の観測が通っても、すべての実行で型を満たすことは証明できません。

## 引数型に収まる戻り値の型はあるか

同じコマンドの `evidence` は、保存された属性情報が許す値と観測値をすべて含み、
そのまま引数に渡せる型が存在するかを示します。

```json
{
  "possible": false,
  "facts_to_parameter": { "included": true },
  "rejected_observation_ids": ["new_nil", "changed", "persisted_outside_enum"]
}
```

`Order#status` の列挙値はすべて `String` に収まります。
しかし、実測した `nil` を一つでも含めると、どのような戻り値の型も `String` に収まりません。
生成された RBS の変更だけではこの問題を解消できません。
一方、列挙外の値でも文字列なら `String` に収まります。
`Order#note` の場合は、実測値が文字列だけでも、すでに属性情報が `nil` を許すため
`facts_to_parameter` に反例が出ます。

[Reader.lowerBound_iff と Reader.least_iff](../../Rbs/ReaderEvidence.lean) は、
保存された値域に観測値を足した集合がこの条件を満たす最小の候補であることを示します。
`Reader.possible_iff` は、戻り値についての任意の述語を候補として、
引数型に収まる候補が存在するための必要十分条件を証明しています。
アダプターは保存された値域から引数型への包含判定と、観測ごとの引数型の判定を組み合わせます。
元の型、静的な比較結果、実測値の判定、終了コードはそのままです。

`possible` が真でも、将来ほかの値が返る可能性は残ります。
偽のとき、実際にその値が呼び出し箇所に届くなら、呼び出し前の条件分岐や呼び出し先での対応が必要です。
[実行例](../../READER_DEMO.md)では、文字列キーでの更新を通じて列挙外の値が保存される過程も確認できます。

## 一度だけ読み、条件付きで渡す場合

同じコマンドの `if_captured_truthy` は、次の条件で引数に渡せるかを調べます。

```ruby
value = order.status
consumer.describe(value) if value
```

この欄では、保存された値域のうち条件を通る部分だけを引数型と比較します。
`skipped_observation_ids` は呼び出しを省く観測、`rejected_observation_ids` は渡した場合に引数型に収まらない観測です。
注文の例では 3 件の `nil` がすべて除かれ、`possible` は真になります。
Ruby では `0` も空文字列も条件を通るため、整数を `String` に渡す問題は残ります。

[Reader.guardedPossible_iff](../../Rbs/ReaderGuard.lean) は、保存された値域と観測値から作る最小の候補について、条件付き判定の必要十分性を証明します。
`Reader.captured_safe` の前提は、読み取りに成功し、その値がこの候補に含まれることです。
条件判定と呼び出しには同じ値を使います。実際の Ruby コードがこの形かどうかは検査しません。
呼び出しを省くと副作用や例外も変わり得るので、この変更が振る舞いを保存する保証もありません。

`consumer.describe(order.status) if order.status` と書くと、最初の値が真なら二度読みます。
最初が `"paid"` でも次が `nil` なら、引数に `nil` が渡ります。
`Reader.repeated_iff` は、モデル上で引数と読み取り後の状態が一致するための必要十分条件を示します。
最初の値が真の場合、二度目の読み取りで同じ値が返り、状態が変わらないことが必要です。
モデル上の文字列の等しさは内容で判定します。Ruby では同じ内容の文字列が別のオブジェクトの場合があります。
`ruby test/reader/guard.rb` で値、読み取り回数、オブジェクトの同一性の違いを確認できます。

## 文字列の列挙型への書き込みと読み出し

対象の属性を 1 つ選び、指定した文字列がそのまま保存され、その後に別の書き込みがないと仮定します。
読み出すとき、既知の文字列ラベルは同じ文字列に、列挙外の文字列は `nil` になるとします。
この条件下で、書き込み側の型が許すどの文字列でも、読み出し側の型に収まるかを調べます。

```sh
.lake/build/bin/rbs-check --enum <<'JSON'
{"id":"keyword","labels":["paid"],"writer":["paid"],"reader":{"required":true,"nullable":false,"type":[{"literal":"paid"}]}}
{"id":"string_key","labels":["paid"],"writer":"String","reader":{"required":true,"nullable":false,"type":[{"literal":"paid"}]}}
JSON
```

最初は合格し、次は `{"written":"unmapped","read":null}` が反例になります。
`labels` と有限の `writer` は、重複のない 1 件以上の文字列の配列です。
`writer` が `"String"` のとき、モデル上のすべての文字列が対象です。
[EnumWrite.unrestricted_iff](../../Rbs/EnumWrite.lean) は、この場合の必要十分条件が、
読み出し側が `nil` とすべての既知ラベルを受け入れることだと証明します。
検査には全ラベルと列挙外の文字列 1 つで足ります。
`"unmapped"` が既知のときは最長のラベルより長い文字列を使います。

[実行例の準備](../../READER_DEMO.md)ができていれば、生成された型を次の手順で調べられます。

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
shop=../railscan/test/fixture/shop
bundle exec ruby script/enum_writer.rb Order#status \
  "$shop/.railscan/facts.json" "$shop/sig/railscan/order.rbs"
```

アダプターは形式 10 または 17 の属性情報から列挙ラベルを読み、生成された `_Record` の読み取りメソッドと `update_columns` の 2 つの定義を調べます。
キーワードは文字列とシンボルの和型から文字列部分を取り出し、`::Hash[::String, untyped]` には全文字列を仮定します。
判定が一致すれば `consistent` で終了コードは 0、不一致なら `inconsistent` で 1、範囲外なら `unsupported` で 2 です。

明示的な文字列の入力が対象です。シンボルや `nil` の書き込み、キーの省略、他の列への更新、整数で保存する列挙型、ラベルと保存値が異なる場合、保存失敗は扱いません。
属性情報だけでは保存値との対応や保存の成功を保証できません。
CI の shop ジョブは、実際の対応表、2 形式の正常な書き込みと反例、生成された型全体での静的検査を繰り返します。

## 書き込みから引数までをまとめて調べる

前節と同じ準備で、読み出した値を呼び出し先に渡せる型が存在するかを調べます。

```sh
bundle exec ruby script/enum_call.rb Order#status ProductCode#describe \
  "$shop/.railscan/facts.json" "$shop/sig/railscan/order.rbs" test/reader/consumer.rbs
```

`static` と `writes` には前の判定とダイジェストが残ります。
`calls` は、書き込みから復元した値を直接渡す場合と、同じ値を条件にして渡す場合を比較します。
全体の終了コードは直接呼び出す場合の結果です。両形式で渡せれば `direct_possible` で 0、反例があれば `direct_blocked` で 1、範囲外なら `unsupported` で 2 です。

| 引数型 | キーワード | 文字列キー | 文字列キーで条件付き |
| --- | --- | --- | --- |
| `String` | 合格 | `"unmapped"` が `nil` に | 合格 |
| `String?` | 合格 | 合格 | 合格 |
| `"pending" \| "paid"` | `"shipped"` | `"unmapped"` が `nil` に | `"shipped"` |

読み出し側だけを `nil` 許容にしても、この表は変わりません。
[EnumCall.possible_iff](../../Rbs/EnumCall.lean) は中間に置ける型が存在するための必要十分条件を、
`EnumCall.blocked` は反例の書き込みが許され、条件を通って引数型に拒否されることを証明します。
書き込みが成功し、値をそのまま保存して読み出す前提です。
実際にこの経路を通るか、メソッド本体が型に従うか、条件分岐を追加しても振る舞いが保たれるかは検査しません。
