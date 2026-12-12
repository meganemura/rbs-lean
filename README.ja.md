# rbs-lean

rbs-lean は、Ruby の RBS 型を検査する Lean 4 製のツールです。
あるレコード型を別のレコード型の代わりに使える条件を証明し、使えない場合は反例を示します。

レコードの検査では、渡す側（代入元）と受け取る側（代入先）でキーの集合が同じ**読み取り専用**のレコードを調べます。
キーは `:id` のような Ruby のシンボルです。
`Hash#key?` と同じように、キーがない場合と、キーがあって値が `nil` の場合を区別します。

| RBS | キーは必須か | nil を許すか | 受け入れるレコード |
| --- | --- | --- | --- |
| `{ id: Integer }` | はい | いいえ | `{id: n}` |
| `{ id: Integer? }` | はい | はい | `{id: n}`、`{id: nil}` |
| `{ ?id: Integer }` | いいえ | いいえ | `{id: n}`、`{}` |
| `{ ?id: Integer? }` | いいえ | はい | `{id: n}`、`{}`、`{id: nil}` |

`n` は任意の整数です。
`String` のフィールドにも、整数を文字列に置き換えた同じ 4 通りの規則が適用されます。
省略可能なキーでも、値が `nil` 以外なら宣言されたスカラー型に従う必要があります。
整数や文字列のリテラル、または 1 つ以上の[スカラー型の和](#スカラーのリテラルと和型)に値を限定することもできます。
このレコードの検査では、レコードの変更やキー集合の異なる型の比較は対象外です。

各結果の適用範囲は[計画と実験の振り返り](PLAN.md)を参照してください。

## ビルドと実行

Lean 4.24.0 と Lake を使います。
検査器に外部依存はありません。

```sh
lake build
echo '{"id":"example","source":{"required":false,"nullable":true},"target":{"required":true,"nullable":false}}' | .lake/build/bin/rbs-check
```


```json
{"id":"example","ok":false,"failed":["missing_key","nil_value"],"witness":{}}
```

例に示したフィールドだけを使い、1 行につき 1 つの JSON オブジェクトを送ります。
最上位の `id` はリクエストを識別する文字列です。
各フィールドには `"type":"Integer"`（既定値）、`"type":"String"`、または `"type":[{"literal":0},{"literal":1}]` のような空でない配列を指定できます。
リテラルが 1 つでも配列に入れてください。
代入できない場合、代入元が受け入れ、代入先が拒否するレコードを反例として示します。
次の順で最初に見つかった反例を返します。

| 失敗の理由 | 反例 |
| --- | --- |
| `missing_key` | `{}` |
| `nil_value` | Ruby の `{id: nil}` に対応する `{"id":null}` |
| `scalar_type` | 代入先の型に含まれない値。たとえば整数を 0 または 1 に限定した型に渡す場合の `{"id":2}` |

代入できる場合は `ok: true` と空の `failed` 配列を返し、反例は返しません。
入力形式に誤りがあれば `error` を返し、リクエスト ID を取得できなければ ID を `null` として処理を続けます。

## スカラーのリテラルと和型

同じ実行ファイルに `--scalar` を指定すると、ある式が表す値がすべて別の式にも含まれるかを調べられます。
両側に空でない配列を指定します。
要素は `"Integer"`、`"String"`、または整数か文字列を値とする `{"literal":value}` です。
複数の要素は和型を表します。
レコードのフィールドにはこの形式の平坦な配列を使えます。
単独の型を調べる場合は交差型も使えます。

```sh
.lake/build/bin/rbs-check --scalar <<'JSON'
{"id":"ints","source":["Integer"],"target":[{"literal":0},{"literal":1}]}
{"id":"strings","source":["String"],"target":[{"literal":""},{"literal":"s"}]}
{"id":"mixed","source":[{"literal":1},{"literal":"s"}],"target":["String","Integer"]}
JSON
```


```json
{"id":"ints","ok":false,"witness":2}
{"id":"strings","ok":false,"witness":"ss"}
{"id":"mixed","ok":true}
```

[ScalarExpr.lean](Rbs/ScalarExpr.lean) では、すべての整数と文字列について、値が型に属する条件を定義しています。
代入元のリテラルはその値自体を検査します。
基本型なら、代入先のどの整数リテラルよりも絶対値が大きい整数か、どの文字列リテラルよりも長い文字列を選びます。
その値を受け入れられるのは、同じ種類の値をすべて含む基本型だけです。

`observations_iff` は、和型が入れ子の場合も含め、どの式でもこの有限回の検査で十分なことを証明します。
`checkSpec_iff` は判定と包含関係が同値であることを示します。
`witness_valid` は返された反例が代入元に属し、代入先に属さないことを保証します。
`witness_some_iff` はそのような値が存在するとき、かつそのときに限って反例が返ることを示します。
[テスト例](test/ScalarExpr.lean)には要素の並べ替えや重複、和型の入れ子、従来のレコード検査のサンプル値 `0` と `"s"` を含むリテラルがあります。

## 複数のキー

両側に `fields` を使うと、任意の空でないキー集合を比較できます。
キーごとに必須かどうかと `nil` を許すかどうかを指定します。
キー名で対応付けるため、両側で順序が違っても構いません。

```json
{"id":"case","source":{"fields":{"name":{"required":true,"nullable":false,"type":"String"},"age":{"required":false,"nullable":true}}},"target":{"fields":{"age":{"required":true,"nullable":false},"name":{"required":true,"nullable":false,"type":"String"}}}}
```


```json
{"id":"case","ok":false,"failed":["age:missing_key","age:nil_value"],"witness":{"name":"s"}}
```

診断はキー名とコロンで始まります。
キーを辞書順に並べ、最初に失敗したキーに基づいて反例を作ります。
ほかのキーには、代入元の型の最初の選択肢から、リテラルそのもの、Integer なら `0`、String なら `"s"` を割り当てます。
この例では Ruby の `{name: "s"}` が代入元に適合し、代入先で必須の `:age` を欠いています。

キー集合の不一致、空のマップ、空のキー名、リクエスト形式の混在は入力エラーです。
入れ子を含め、各 JSON オブジェクト内でプロパティ名は一意でなければなりません。
たとえば `"x"` と `"\u0078"` は同じキーを表します。
値が同じでも名前の重複は入力エラーです。
最上位の `id` が重複すると、エラー応答は `id: null` になります。

## Lean で証明すること

[Rbs.lean](Rbs.lean) の `Spec` は、受け入れるレコードの集合の包含関係で代入可能性を定義します。
`required_preserved`、`nullable_preserved`、`scalar_preserved` は、この定義からキーの有無、nil、スカラー型に関する制約を導きます。
`sample_accepts` は各フィールドがそのスカラー型のサンプル値を受け入れることを示します。
代入先もその値を受け入れた場合、代入元のほかの値から反例を探せる根拠を `ScalarExpr.probe_iff` が与えます。
`base_iff` は両側が基本型の場合に従来の判定と一致することを示します。
実行ファイルはフラグとスカラー型を直接検査します。
`checkSpec_iff` は受け入れる代入がちょうど `Spec` を満たすものであることを、`failure_iff` は各診断が対応する反例と一致することを証明します。

[Rbs/Multi.lean](Rbs/Multi.lean) では、レコードは各キーに観測結果を割り当てます。
`Multi.Spec` はレコード全体についての条件です。
`Multi.spec_perm` は対応付けたフィールドの順序が結果に影響しないことを示します。
`Multi.checkSpec_iff` はキーごとに独立して検査すればレコード全体の条件を判定できることを示します。
`Multi.failure_witness` は各フィールドの失敗からレコード全体の反例を作れることを証明します。
後者 2 つには、キーごとにフィールドの型の組が一意に決まるという `Multi.WellFormed` が必要です。

任意の組のリストに対しては、`Multi.verdict` が `Multi.validate` で整合性を確認します。
同じキーに矛盾する組があれば入力エラーになりますが、同一の組の繰り返しは整合性を損ないません。

CLI は両側のマップを別々にデコードして [`Alignment.verdict`](Rbs/Alignment.lean) を呼びます。
`Alignment.Spec` は元のマップに対して代入可能性を定義します。
Lean はデコード後のすべてのマップの組について次を証明します。

- `input_error_iff` はキー集合が異なる場合に限り、必ず入力エラーになることを示します。
- `aligned_keys`、`aligned_unique`、`aligned_field` は各キーが 1 回だけ現れ、元の両マップでその名前に対応する型を持つことを示します。
- `verdict_iff` は失敗のリストが空であることと、キー集合が一致し、レコード集合の包含関係が成り立つことが同値だと示します。
- `verdict_witness` は各診断が元の代入元マップで受け入れられ、代入先マップで拒否されるレコードを示すことを証明します。

対応付けの証明から直接 `Multi.WellFormed` が得られるので、二次時間の整合性検査を繰り返す必要はありません。
生の JSON のデコードは証明の対象外です。
CLI は読み込み時に名前の重複、空のマップ、空のキーを検査します。
デコーダー、反例の表示、Ruby スクリプト、Steep 自体は別途テストします。

## 基本の検査を実行する

Lean と Ruby をインストールし、リポジトリのルートで実行します。

```sh
./script/check_core.sh
```

検査器をビルドし、実行ファイルが読み込む宣言を監査します。
次に `test/` 内のすべての Lean の例を警告もエラーとして検査し、Ruby で CLI のテストケースを実行します。
外部 gem は不要です。
バージョンを固定したほかの検査器との比較は別に実行します。

[監査スクリプト](script/Audit.lean)は、非公開の補助定義も含め、`Main` とインポートした `Rbs` モジュールのすべての宣言に `Lean.collectAxioms` を適用します。
許可する公理は `propext`、`Classical.choice`、`Quot.sound` だけです。
未証明の箇所があると `sorryAx` が入るため、監査は該当する宣言名を示して失敗します。
主要な判定と反例に関する定理が残っていることも確認します。
定理の主張が意図した仕様を表しているかどうかは、モデルを変更するときに人が確認してください。

[対応付けのテスト](test/Alignment.lean)では挿入順の変更、キーの削除、表記の変更を試します。
[検証のテスト](test/Validation.lean)では、代入元のすべてのレコードにあるキーを欠落と誤判定しかねない、矛盾する項目を作ります。
CLI のテストは Ruby の標準ライブラリを使い、キーが 1 つの代入全 64 通りと 2 つの代入全 4,096 通りを検査します。
さらに対照例 4 件（Integer の明示、欠落キーと必須の String の組み合わせ、キーが 5 つの例、引用符付きのキー）と不正な入力 22 件を検査します。

## Steep と比較する

Ruby 3.4、Steep 2.1.0、RBS 4.2.0、Prism 2.1.0 をインストールして実行します。

```sh
ruby script/compare_steep.rb
```

スクリプトは実際に Ruby の呼び出しと RBS の宣言を生成し、Steep を実行して判定の違いを報告します。
キーが 1 つの場合、このモデルが拒否する代入のうち Integer と String で各 3 件、計 6 件を Steep が受け入れます。
いずれも省略可能なキーを必須のキーに渡す場合で、反例は `{}` です。
必須の `Integer` では、存在しないキーを読むと `nil` になり、算術演算が失敗することがあります。
必須の `Integer?` では `[]` で読むだけでは違いが分かりませんが、`key?` で区別できます。

Integer のキーが 2 つの代入 256 通りのうち、モデルが拒否して Steep が受け入れるのは 63 件です。
たとえば `{ id: Integer, ?age: Integer }` は `{id: 0}` を受け入れますが、このレコードには `{ id: Integer, age: Integer }` で必須の `:age` がありません。
この比較では、キーの有無を区別する解釈と判定がどれだけ一致するかを調べます。

## RBS::Test で具体的な値を比較する

同じ gem を使い、値の比較とメソッドフックの独立した例を実行します。

```sh
ruby script/compare_runtime.rb
ruby test/runtime/record.rb
```

[Values.lean](script/Values.lean) は、キーが 1 つのレコード型 8 種類について、それぞれ 4 つのレコードに対して `Accepts` を直接評価します。
Ruby 側はパースされたフィールドと省略可能かどうかを確認し、`RBS::Test::TypeCheck#value` を呼びます。
ここで調べるのは引数 1 つずつの適合性です。
Steep の実験では、ある型の引数をすべて別の型として安全に使えるかを調べます。

RBS::Test 4.2.0 はモデルが拒否するレコードを 8 件受け入れます。

| 条件 | シグネチャの例 | 引数の例 | 件数 |
| --- | --- | --- | --- |
| 省略可能なキーがあり、値のスカラー型が違う | `{ ?id: Integer }` | `{id: "s"}` | 4 |
| 省略可能で nil を許さないキーに nil を明示する | `{ ?id: Integer }` | `{id: nil}` | 2 |
| nil を許す必須キーがない | `{ id: Integer? }` | `{}` | 2 |

[Ruby の例](test/runtime/record.rb)は[実際の型定義](test/runtime/sig/record.rbs)を読み込み、`rbs/test/setup` を使います。
まず必須の Integer が文字列を拒否し、ゼロを受け入れることを確認します。
上の表の 3 例はいずれもフックの検査を通ります。
このバージョンではレコードの検査が `fields` を順にたどり、`[]` で各値を読みます。
パーサーは省略可能なキーを `optional_fields` に格納するため、このループでは検査されません。
通常の空の Hash で存在しない必須キーを読むと nil になります。
最初の 2 例は省略可能なキーの値が未検査であることを示します。
3 例目の解釈は、必須キーが存在自体を保証するのか、読み出した結果だけを保証するのかにも左右されます。

## 静的検査の不一致を最小化する

```sh
ruby script/compare_steep.rb --reduce
```

Steep が受け入れて Lean が拒否する Integer のキーが 2 つの型の組について、元のキー名を保ったまま片方だけを残す 2 通りを試します。
両方の検査器で候補を再検査します。
次に、縮小したプログラムに実際のメソッド本体を加えて Steep を実行し、同じ Ruby コードを Lean の反例と正しい対照例で動かします。
Steep の各実行には、必ず引数の型不一致を報告するはずの呼び出しも含めます。

63 件の不一致はキー名ごとに 3 件、計 6 件に絞られます。
2 件は `nil + 1` で `NoMethodError` を送出します。
残りの 4 件では `key?` で必須キーの欠落を確認できます。
空のキー集合を扱わない現在の対象範囲では、これが最小のキー数です。

[算術演算だけの例](test/steep)は Lean に依存しません。
指定バージョンの gem を使い、`test/steep` で次のコマンドを実行します。
Steep は型エラーを報告しません。
最後のコマンドは意図的に例外を発生させます。

```sh
steep check -j1
ruby lib/example.rb
```

## 検査器の比較結果を再現する

外部の検査器には専用の bundle を使います。
Ruby 3.4.8 と Lean のツールチェーンをインストールした x86-64 Linux で、リポジトリのルートから実行します。

```sh
BUNDLE_GEMFILE=test/observations/Gemfile BUNDLE_FROZEN=true bundle install
sh script/check_observations.sh
```

比較スクリプトを `--check` 付きで実行し、引数のフックと算術演算の例も再実行します。
[基準データ](test/observations/baseline.rb)と外部の検査器の判定を 1 件ずつ照合するので、診断の総数が同じでも対象のケースが変われば検出できます。
変化があれば反例と検査器のバージョンを確認してください。
検査器側で修正された可能性もあります。
新たな違いを調べるには `--check` を外して実行します。

Verify ワークフローでは基本の検査と比較結果の検査を別のジョブで実行します。
基本の検査には外部の検査器の gem は不要です。

## RBS の型を単独で調べる

比較用の bundle をインストールし、リポジトリのルートで実行します。

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/scalars.rb 'Integer' '0 | 1 | 2'
bundle exec ruby script/scalars.rb '0 | "s"' 'Integer | String'
bundle exec ruby script/compare_scalars.rb
```

最初のコマンドは反例として 3 を返します。
RBS::Test で代入元の型がこの値を受け入れ、代入先が拒否することを確認します。
2 つ目の代入は成功します。
アダプターは RBS パーサーで単独の型を読み、和型を平坦化します。
修飾のない Integer と String は、プロジェクトの型エイリアスや字句スコープを考慮せず、組み込みクラスとして解釈します。
nil や型引数など、それ以外の構文は拒否します。
証明はデコード後の式から始まります。
パース、平坦化、JSON の受け渡しは別途テストします。

14 種類の型から作る順序付きの組は 196 通りです。
生成した呼び出しでは Steep 2.1.0 と Lean の判定が一致しました。
RBS::Test 4.2.0 でも 125 件の反例をすべて確認できました。
この有限の比較から、ほかの型でも外部の検査器の判定が一致するとは限りません。

## 交差型が空かどうかを調べる

```sh
bundle exec ruby script/scalars.rb 'String & ("s" | 1)' '"s"'
bundle exec ruby script/scalars.rb 'Integer & String' '0'
bundle exec ruby script/compare_intersections.rb --scarp --reduce
```

どちらの代入も成功します。
最初の代入元は `"s"` を含みます。
2 つ目の代入元には値が 1 つもないため、どの型にも代入できます。
どちらかの式に交差型がある場合、スカラー用の CLI は `source_empty` と `target_empty` も返します。
交差型には 2 つ以上のオペランドが必要で、それぞれが選択肢を表す空でない配列です。
最初の問い合わせを JSON で表すと次のようになります。

```json
{"id":"one","source":[{"intersection":[["String"],[{"literal":"s"},{"literal":1}]]}],"target":[{"literal":"s"}]}
```

[Intersection.lean](Rbs/Intersection.lean) は、和型と交差型が入れ子でも、列挙された各リテラルと基本型ごとに列挙されていない値を 1 つずつ調べれば包含関係を判定できることを証明します。
値が型に属するかどうかは、基本型と列挙されたリテラルに等しいかどうかだけで決まります。
検査器は、対象の型が `Integer & String` に含まれれば空と判定します。
レコードのフィールドには引き続き、値を少なくとも 1 つ持つスカラー型が必要で、交差型は使えません。

生成した 324 件の呼び出しのうち、RBS::Test で 186 件の反例を確認しました。
Steep と Scarp はともに、モデルが受け入れた 33 件を拒否しました。
うち 20 件は代入元が空でした。
反例の縮小では両方の構文木からオペランドを削除して候補を再検査し、判定の食い違う方向と代入元が空かどうかを保ちます。
[単独で動く例](test/intersection)で最初の問い合わせを再現できます。
`bundle exec ruby test/intersection/replay.rb` で両検査器の診断と RBS::Test の引数フックを確認してください。
静的検査器は安全な引数でも保守的に拒否することがあります。
この例はその判定精度の違いを示します。

## レコード全体で反例を再検証する

同じ bundle を使い、シンボルのキー集合が等しく空でないレコード型を単独で検査します。
各フィールドには、対応する型のうち nil 以外の型が少なくとも 1 つ必要です。
省略可能なキーには `?id`、nil を許す値には `Integer?` または `Integer | nil` を使います。

```sh
bundle exec ruby script/records.rb '{ ?id: 0 | 1, kind: "book" }' '{ id: Integer, kind: "book" }'
bundle exec ruby script/records.rb '{ id: Integer, kind: "book" }' '{ kind: "book", id: 0 | 1 }'
```

最初の反例は `{kind: "book"}`、次の反例は `{id: 2, kind: "book"}` です。
各反例について、`presence` は Ruby の `key?` で必須キーの存在を確認し、存在するキーの値を RBS::Test で検査します。
`runtime` はレコード全体を RBS::Test に渡します。
キーを省略できる場合や値が nil でもよい場合には、両者の結果が異なることがあります。

`kind: "book"` が必須の型の順序付きの組 256 通りでは、キーの有無を区別する方法で 211 件の反例をすべて再現できました。
Steep と Scarp はモデルが拒否した 15 件を受け入れました。
すべて省略可能なキーが必須に変わるケースでした。
RBS::Test は反例のうち 130 件を代入先で受け入れました。
これは[キーが 1 つの場合の結果](#rbstest-で具体的な値を比較する)と整合します。
これらの件数は、型の代入可能性と個々の値が型に属するかどうかという異なる問いに対応します。

## 同じ呼び出しで Scarp と比較する

比較用の bundle を使い、呼び出しを生成して比較するコマンドに `--scarp` を渡します。

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/compare_steep.rb --reduce --scarp
bundle exec ruby script/compare_scalars.rb --scarp
bundle exec ruby script/compare_records.rb --scarp
```

比較テストでは、これらのコマンドに `--check` を付けて実行します。
Scarp 0.1.0 と Steep 2.1.0 は同じ生成ファイルを読みます。
どちらの検査器も既知の引数の型不一致を報告する必要があります。
実行スクリプトは、Lean モデルとの不一致を縮小する前に、どの呼び出し箇所が拒否されたかを比較します。
検査器の異常終了、対照例の診断漏れ、予期しない診断があれば実行を中止します。

レコード 320 件とスカラー 196 件で両検査器の判定が一致しました。
どちらも、キーがないため実行時に例外が発生する単独の例を受け入れました。
したがって両者の判定が一致しても、キーの存在が保証されるかどうかは分かりません。
この実験で比較するのは生成した呼び出しに対する判定だけで、診断文の表現は比較しません。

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
[Reader.checkSpec_iff](Rbs/Reader.lean) は、3 回の包含判定がすべて成立することと、属性情報と生成した型の値域が等しく、その全体を引数に渡せることが同値だと証明します。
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
[Reader.rejection_iff](Rbs/Reader.lean) はどの条件が値を拒否するかを厳密に示します。
`Reader.compatible_observation_iff` は、静的な比較に成功した場合、3 つの条件をすべて満たすことと保存された属性情報がその値を許すことが同値だと証明します。

[サンプルを Rails で再現する手順](READER_DEMO.md)では、NOT NULL の列に列挙外の文字列が保存されていると、再読込した注文でも `status` が `nil` になる例を示します。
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

[Reader.lowerBound_iff と Reader.least_iff](Rbs/ReaderEvidence.lean) は、
保存された値域に観測値を足した集合がこの条件を満たす最小の候補であることを示します。
`Reader.possible_iff` は、戻り値についての任意の述語を候補として、
引数型に収まる候補が存在するための必要十分条件を証明しています。
アダプターは保存された値域から引数型への包含判定と、観測ごとの引数型の判定を組み合わせます。
元の型、静的な比較結果、実測値の判定、終了コードはそのままです。

`possible` が真でも、将来ほかの値が返る可能性は残ります。
偽のとき、実際にその値が呼び出し箇所に届くなら、呼び出し前の条件分岐や呼び出し先での対応が必要です。
[実行例](READER_DEMO.md)では、文字列キーでの更新を通じて列挙外の値が保存される過程も確認できます。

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

[Reader.guardedPossible_iff](Rbs/ReaderGuard.lean) は、保存された値域と観測値から作る最小の候補について、条件付き判定の必要十分性を証明します。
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
[EnumWrite.unrestricted_iff](Rbs/EnumWrite.lean) は、この場合の必要十分条件が、
読み出し側が `nil` とすべての既知ラベルを受け入れることだと証明します。
検査には全ラベルと列挙外の文字列 1 つで足ります。
`"unmapped"` が既知のときは最長のラベルより長い文字列を使います。

[実行例の準備](READER_DEMO.md)ができていれば、生成された型を次の手順で調べられます。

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
[EnumCall.possible_iff](Rbs/EnumCall.lean) は中間に置ける型が存在するための必要十分条件を、
`EnumCall.blocked` は反例の書き込みが許され、条件を通って引数型に拒否されることを証明します。
書き込みが成功し、値をそのまま保存して読み出す前提です。
実際にこの経路を通るか、メソッド本体が型に従うか、条件分岐を追加しても振る舞いが保たれるかは検査しません。

## 単一引数のメソッドをバージョン間で比較する

引数を今までどおり渡せて、その引数に対する戻り値の約束も守れるかを調べます。

```sh
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
bundle exec ruby script/method.rb Process.uid= \
  test/method/process-4.3.0.rbs test/method/process-4.2.0.rbs
```

置き換え候補を先に、元の型を後に指定します。対象メソッドは実行しません。
RBS の `core/process.rbs` から宣言を抜粋した例です。
`Process.uid=`、`Process.euid=`、`Process.egid=` の 3 件では、
4.3.0 で `(Integer) -> Integer` を残して `(String) -> String` が増えました。
いずれも置き換え可能です。逆方向では文字列の引数を受け入れられず、空文字列が反例になります。

引数と戻り値を別々に和型にすると、対応関係が失われます。
例えば、引数が `0` のとき、和型を組み合わせた宣言は空文字列を返すことを許します。
元のオーバーロードではこのとき戻り値は整数です。これは型の違いを示す反例で、実際の戻り値の予測ではありません。

対象はクラスまたはモジュールに直接定義した `Owner#name` か `Owner.name` です。
各オーバーロードには必須の位置引数が 1 つあり、引数と戻り値には読み取りメソッドと同じ型の範囲を使います。
ブロック、キーワード、型変数、対象へのミックスイン、曖昧な宣言は扱いません。
置換可能なら `substitutable` で終了コードは 0、反例があれば `incompatible` で 1、範囲外なら `unsupported` で 2 です。
反例には引数だけの場合と、引数と戻り値の両方を示す場合があります。

戻り値の `null` は nil を表します。
JSONL モードの `--method` では、`id`、置き換え候補の `source`、要求される型の `target` を指定します。
両側とも 1 件以上のオーバーロードを配列で渡し、各要素の `argument` と `result` は `--observe` と同じ必須フィールドの形式で表します。

[Method.probes_iff](Rbs/Method.lean) は、引数と戻り値それぞれについて、`nil`、各リテラル、列挙外の整数と文字列を代表値にすれば全域を検査できることを示します。
`Method.witness_none_iff` と `Method.witness_valid` は判定の必要十分性と反例の妥当性を証明します。
`Method.singleton_iff` は引数の反変性と戻り値の共変性を、`Method.trans` は置換の推移性を示します。

複数の宣言に同じ引数が合う場合は、対応する戻り値の和を許します。
呼び出し成功時の値の関係が対象です。宣言順による推論の違い、例外、同一性、副作用、実際のメソッド探索は証明範囲外です。
`bundle exec ruby test/method/check.rb` に RBS 4.3.0 の `core/process.rbs` のパスを渡すと、両版のファイルのハッシュと抜粋との一致も確認できます。

## 同じ引数に複数のオーバーロードが合う場合

`bundle exec ruby test/method/overlap.rb` で、次の 2 つの宣言の順序を入れ替えて比較できます。

```rbs
class Choice
  def pick: (1) -> String
          | (Integer) -> Integer
end
```

| 引数 | Steep と Scarp でリテラルが先 | 整数型が先 | Lean と RBS::Test での実測 |
| --- | --- | --- | --- |
| リテラル 1 | String | Integer | 両順序で "example" と 7 を受理 |
| リテラル 2 | Integer | Integer | 両順序で 7 を受理、"example" を拒否 |
| Integer と宣言した変数 | Integer | Integer | 実際の値ごとに検査 |

リテラルが先なら `pick(1).upcase`、整数型が先なら `pick(1).bit_length` を使う呼び出し側を用意しました。
どちらも Steep と Scarp から呼び出し側への診断はありません。
一方、RBS::Test は `Choice#pick` の戻り値として前者で 7 を、後者で "example" を許し、どちらも呼び出し側で `NoMethodError` になります。
戻り値を供給するテスト用の実装は静的検査の対象外です。意図的に型エラーを起こす検査用コードは別ファイルに分けています。

`(Integer)` を `(2)` に変えて重なりをなくすと、宣言順を変えてもリテラルの推論結果は同じです。
想定外の値は呼び出し側に届く前に RBS::Test が拒否します。
[Method.of_perm](Rbs/Method.lean) は、結果の和を取るモデルで宣言順を入れ替えても置き換え可能であることを証明します。
`Method.pair_iff` は、対応する引数と結果のリテラルを 1 組追加して受理を検査する方法を正当化します。
実測した 16 組で RBS::Test との判定が一致しました。静的検査器が常に最初の宣言を選ぶという一般的な証明にはなりません。

## 最初に合う宣言の戻り値だけを信頼できるか

通常は両側で結果の和を比較します。`--first` はそれぞれの引数の値について最初に合う宣言を選びます。
`--trust-first` は 1 つの契約を対象に、実装が一致するどの結果を返しても、最初の宣言だけを信頼した呼び出し側が受け取れるかを検査します。

```sh
bundle exec ruby script/method.rb --first Process.uid= \
  test/method/process-4.3.0.rbs test/method/process-4.2.0.rbs
bundle exec ruby script/method.rb --trust-first Process.uid= test/method/process-4.3.0.rbs
```

Process の例は重なりがなく、どちらも通ります。
Choice の例では、リテラルが先なら `{"argument":1,"result":0}`、整数型が先なら `{"argument":1,"result":""}` が反例になります。
RBS::Test を通した実行でも、それぞれ `0.upcase` と `"".bit_length` で例外を再現できます。

[Method.trust_first_iff](Rbs/Method.lean) は、モデル上のすべての引数と引数を受け取る側の型について必要十分条件を証明します。
最初の戻り値の型を受け取れる呼び出し側が、一致するほかの宣言の結果もすべて受け取れることが条件です。
検査に失敗すると、最初の戻り値の型そのものを引数型とする呼び出し側が反例を拒否します。
宣言が重なっていても、最初の戻り値の型がほかの結果をすべて含めばこの条件を満たします。

JSONL の `--method` では `source_policy` と `target_policy` に `"first"` か `"union"` を対で指定できます。
両方省略すると従来どおり結果の和を使います。
`Method.Policy.witness_none_iff` と `Method.Policy.witness_valid` は 4 通りの組み合わせすべてを扱います。
ここで選択に使うのは引数の値です。
値が 1 でも、変数に Integer という型が付いていると、静的検査の選択とは異なる場合があります。

## 式に付く型を指定してオーバーロードを選ぶ

```sh
bundle exec ruby script/static_call.rb Choice#pick test/method/choice.rbs 1 String
bundle exec ruby script/static_call.rb Choice#pick test/method/choice.rbs Integer String
```

最初の例は引数の式の型が `1` で、先頭の宣言が選ばれ、戻り値は `String` に収まります。
次は式の型が `Integer` で、2 番目の宣言が選ばれ、戻り値の反例は `0` です。
検査は指定した式の型全体を受け取れる最初の宣言を選び、そこから返り得るすべての値を呼び出し側の要求と照合します。

成功は `accepted` で終了コード 0、戻り値の不一致は `incompatible` で 1、一つの宣言で引数型全体を受けられなければ `no_overload` で 1、入力が範囲外なら `unsupported` で 2 です。
JSONL モードの `--static-call` には、`id`、オーバーロードのリスト `method`、必須フィールドの形式で表した引数の型 `argument` と呼び出し側が要求する型 `consumer` を渡します。
`selected` は 0 から始まる宣言の位置です。
該当する宣言がなければ `null` になります。
[StaticCall.choose_iff](Rbs/StaticCall.lean) はこの選択を、`literal_selection` はリテラル 1 つの型を与えた場合に値での選択と一致することを証明します。
`accepted_iff` は選択した宣言の戻り値がすべて呼び出し側の要求を満たすかを検証します。

[ローカル変数の導入・展開の実験](READER_DEMO.md#when-the-argument-moves-into-a-local)では、4 件の予測を実際の変更・ロールバックと比較しました。
コマンドは引数式の型と呼び出し側の要求を明示的に受け取ります。
この実験では引数の情報を対象メソッドの宣言から独立に取得します。
整数リテラルなら Prism で値を読み、単純なローカル変数なら呼び出しを除いた別環境で直前の局所変数の型を調べます。
呼び出し側の要求は引き続き手で指定します。

同じリテラルでも Steep が引数に付けた型は、宣言順によって `1` と `Integer` に変わりました。
この型を予測に使うと、選択後の情報に依存する恐れがあります。
実験では Ruby の内容を固定して宣言順を変え、予測を出してから実際の引数と呼び出しの型を取得し、Ruby と RBS の SHA-256 も照合します。

`StaticCall.widening_order` は、引数型を広げても、それまで選ばれた宣言より前の宣言に移らないことを証明します。
後の宣言に移る場合や、どの宣言にも合わなくなる場合があります。
戻り値型が保たれる保証はありません。式の抽出、別環境での型の取得、編集の正しさは証明の対象外です。

## 入れ子の呼び出しで戻り値を渡す先を特定する

```sh
bundle exec ruby script/nested_call.rb test/method/nested/client.rb test/method/nested/client.rbs
```

`sink.accept(choice.pick(1))` の `sink` は `Client#consume` の 2 番目の引数です。
同じ位置の RBS の型 `::Sink` から `Sink#accept` を特定し、その唯一の引数型を調べます。
内側の `Choice#pick` も同じ手順で特定します。
出力には各メソッド名、0 から数えた引数位置、文字単位の半開区間と、
Ruby の `source_sha256`、RBS の `sha256` が含まれます。

この例の戻り値は `String` に適合します。
`key = 1` を導入して `key` を渡すと、選ばれる宣言の戻り値型が `Integer` に変わり、反例は `0` です。
`String | Integer` を受け取れる場合は両方とも適合します。
[実際の編集](READER_DEMO.md#an-explicit-sink)でも両方向を照合しました。

Lean の判定と終了コードは `static_call.rb` と共通です。
対象は注釈のない単一クラスの、戻り値を使わないインスタンスメソッド 1 件です。
2 つのレシーバーは異なる必須引数から取り、その型をトップレベルのクラスの絶対名で指定します。
内側の引数は非負の十進整数か、直前にその整数を代入した新しいローカル変数に限ります。
変数の場合は、正規化した代入と `nil` だけを別の Steep 環境で検査します。
レシーバーを解決できない場合、受け取り側のオーバーロード、`untyped` の引数は対象外です。
構文の読み取り、代入列への変換、別環境での型の取得、宣言と実装の一致は証明の前提です。
与えた Ruby コードは実行しません。

### 再代入後に呼び出されるのはどのオブジェクトか

```sh
bundle exec ruby script/nested_call.rb test/method/nested/aliases.rb test/method/nested/aliases.rbs
```

`saved = sink` の後に `sink = other` としても、`saved` は元のオブジェクトを指します。
出力には引数名とコピーの列が含まれます。
`saved.accept(choice.pick(1))` の受け手は位置 1 で、`String` を受け取れます。
代入の順序を逆にすると位置 2 になり、`Integer` を要求します。
同じ型のオブジェクトを両方に渡すと、型の判定だけでは違いが分かりません。
[CRuby のテスト](test/method/origins.rb)ではオブジェクトの同一性を調べます。

JSONL の `--origins` に重複のない引数名、`[代入先, 代入元]` の列、最後に読む変数名の列を渡します。

```json
{"id":"save","parameters":["choice","sink","other"],"copies":[["saved","sink"],["sink","other"]],"reads":["saved","choice"]}
```

成功時の `positions` は 0 から数えた引数位置で、この例では `[1,0]` です。
未定義の変数を読むと、コピー先を使わない場合も `ok: false` と `failed: ["unbound"]` を返し、Ruby 側では対象外とします。
空の変数名や重複した引数名は入力エラーです。

[Origins.positions_iff](Rbs/Origins.lean) は、返した位置から初期値を読み取ると代入列の実行結果を再現でき、すべての初期値で再現できる位置列はこれに限ると証明します。
同じオブジェクトを複数の引数に渡す場合も含みます。
整数の代入の前には、分岐のないローカル変数のコピーだけを許します。
[タプルの転送](TUPLES.md)にもこの検査を使います。オブジェクト自体への変更は別途検証が必要です。

### 保存したレシーバーの展開で呼び出し先は変わるか

```sh
bundle exec ruby script/nested_call.rb --edit test/method/nested/aliases.rb test/method/nested/inlined.rb test/method/nested/aliases.rbs
```

外側と内側のレシーバーを Ruby の評価順に比べます。
この例では `changed`、終了コード 1 となり、反例は `[1,0]` から `[2,0]` への変化です。
外側の呼び出し先が第 2 引数から第 3 引数へ移ります。
両方に同一オブジェクトを渡すと差が隠れます。
[編集テスト](READER_DEMO.md#inlining-a-saved-receiver)では同じ型の別オブジェクトも使います。

`preserved`（終了コード 0）は、両側で参照先が確定し、任意の初期値でレシーバーの列が一致することを表します。
個別の型検査結果は `before` と `after` に残ります。両方とも型が通っても、参照先は変わることがあります。
対象メソッド、引数名、呼び出すメソッド名、整数値、引数式の種類が同じ場合に限り、対象外の入力は終了コード 2 とします。

JSONL の `--origin-edit` には `id`、`parameters`、`before`、`after` を渡し、後の 2 つに上記の `copies` と `reads` を指定します。
成功すると `positions` を返します。差があれば `failed: ["positions"]` と `witness` に編集前後の位置列が入ります。
どちらかで未定義の変数を読むと `failed: ["unbound"]` を返し、Ruby 側では対象外とします。
[OriginEdit.preserved_iff](Rbs/OriginEdit.lean) は全初期値についての同値性を証明し、
`changed_iff` は位置を区別した反例を、`shared_inputs` はその差が隠れる初期値の条件を検証します。
比較対象は順序付きの読み取りです。副作用、メソッド本体、途中のすべてのローカル変数の値は比較しません。

## キーワードが位置引数に変わっても型は通るか

`def show(data = "jam", name: "none")` が `name` を返す例で、
`(?String, ?name: String) -> String` は位置引数とキーワード引数の両方を許します。
`name = "tea"` の後の `show(name:)` を `show(name: "tea")` に展開すると結果は `"tea"` です。
`show("tea")` も Steep と Scarp を通過しますが、`name` には既定値の `"none"` が入ります。

```sh
dir=test/method/binding
bundle exec ruby script/binding_edit.rb "$dir/before.rb" "$dir/positional.rb" "$dir/ticket.rbs"
```

[検査と実編集の再現方法](BINDINGS.md)では、必須・任意の区別とキーワード名を Ruby と RBS の間で照合します。
[Lean の証明](Rbs/Binding.lean)は値に加え、引数を渡したか、省略して既定値を使ったかを区別します。
どちらも `nil` の場合も区別されます。
実行した 2 件の呼び出しに対応する引数の束縛だけを検証し、構文の読み取り、メソッド本体や戻り値は証明の対象外です。

## 位置引数とキーワード引数を受ける宣言を置き換えられるか

```sh
dir=test/method/binding
bundle exec ruby script/call_shape.rb Ticket#show "$dir/required_name.rbs" "$dir/ticket.rbs"
```

新しい宣言を先に渡します。省略できた `name:` を必須にすると、以前は有効だった `show("s")` が反例になります。
成功なら `substitutable` で終了コード 0、反例があれば `incompatible` で 1、対象外なら `unsupported` で 2 です。

[Lean の証明](Rbs/CallShape.lean)は、位置引数 1 個、キーワード引数 1 個の宣言について、以前の全呼び出しが引き続き通り、戻り値型の保証も維持されるかを判定します。
省略と `nil` は別々に扱います。
[実験](BINDINGS.md#compare-all-admitted-calls-across-two-signatures)では、同じ型を持つ 2 メソッドに `payable(200, tax: 20)` を渡すと 220 と 200 が返りました。
この比較は戻り値が型に入るかを扱い、計算結果の一致は保証しません。

## 同じ整数を計算するか

`Invoice#payable` は金額に `tax || 0` を加え、`Estimate#payable` は金額だけを返します。
[計算式の比較](ARITHMETIC.md)では、両方の RBS が受け取れる `payable(0, tax: 1)` を反例として生成します。
実際に CRuby でも戻り値は 1 と 0 でした。

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/arithmetic.rb Invoice#payable Estimate#payable "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

整数リテラル、位置引数、キーワード引数の `||` による整数へのフォールバック、加算を扱います。
[Lean](Rbs/Arithmetic.lean) で省略・明示的な nil・整数を区別した 5 入力での一致が、負の数を含む任意の整数での一致に必要十分だと証明しました。
Ruby と RBS の読み取りと組み込みの整数加算を前提とし、演算子の再定義や副作用は扱いません。

[Lean で再検証できる証明ファイル](test/Payable.lean)は、実際の `extract-local` によって
`tax || 0` を `surcharge` に切り出す前後で、シグネチャが許す全入力の計算結果が一致することを示します。
[入力ファイルとの照合手順](PROOF_FILES.md)も用意しています。
一方、`tax || 1` に変えると Steep と Scarp は通りますが、`payable(0)` の結果は 0 から 1 に変わります。

## 非負の入力に nil が返るか

`Discount#price` のシグネチャは `(Integer) -> Integer?` です。
[実装を検査する](PIECEWISE.md)と、元のメソッドは負の入力でのみ nil を返します。
最初の条件を `amount < 0` から `amount <= 0` に変えると、入力 0 が反例となり、戻り値が 0 から nil に変わります。

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/piecewise.rb Discount#price "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

[Lean の証明](Rbs/Piecewise.lean)はゼロとの比較で分岐し、nil または整数の一次式を返すメソッドを対象にします。
`nil_signs` は nil を返す符号の集合、`nonnegative_safe` はすべての非負入力で整数を返すかを示します。
対象の実装が実際に呼び出され、整数演算が通常どおり動くことが前提です。

## サブクラスでも呼び出し側の条件は十分か

[呼び出し側](test/method/guarded/probe.rb) は負の入力で早期リターンし、
それ以外では `price(n).bit_length` を呼びます。[検査結果](PIECEWISE.md#does-the-caller-guard-cover-every-supplied-implementation)
を見ると、同じシグネチャでも `Discount#price(0)` は 0 を、
`Seasonal#price(0)` は nil を返します。`n <= 0` で早期リターンすれば、
どちらの実装でも呼び出しに到達した全整数について結果が Integer になることを
[Lean](Rbs/GuardedPrice.lean) で証明できます。実行時に選ばれる実装が
検査対象に含まれていることが前提です。

元の shop の実装で、負の入力を除いてから `saved = n`、`n = other` と
代入すると、[最初の条件](PIECEWISE.md#which-value-did-the-guard-check) は
`price(saved)` には有効です。`price(n)` は `n = 0, other = -1` で
nil を返します。[Lean](Rbs/GuardedCopies.lean) は代入を辿って
呼び出しに渡る値の由来を求め、失敗する場合は元の入力を構成します。

[受け手の代入](PIECEWISE.md#which-receiver-reaches-the-call) でも結果が変わります。
`saved = discount`、`discount = replacement` の後では、同じシグネチャでも
`saved.price(0)` は 0、`discount.price(0)` は nil を返します。
[Lean](Rbs/GuardedReceiver.lean) は各受け手の由来に応じて検査する実装を選びます。
検査から漏れたサブクラスで呼び出しが失敗する例も CRuby で確認できます。

[継承したメソッド](PIECEWISE.md#which-class-defines-an-inherited-method) では、
受け手が Holiday でも、ゼロで nil を返す実装は親の `Seasonal#price` です。
[Lean](Rbs/PriceLookup.lean) で、指定したクラスとその子孫のそれぞれについて
最も近い定義が選ばれることを証明しました。対象は入力した継承階層の範囲です。

## 同じ読み取りメソッドを継承すると返り値の型も同じか

[RBS 4.2.0 自身のシグネチャ](GENERIC_READERS.md) では、6 クラスが
`SingleEntry#name` を継承します。5 クラスでは `RBS::TypeName`、
`GlobalEntry` では `Symbol` を返します。[Lean](Rbs/GenericReader.lean)
で型変数に対応する型引数の選択を証明し、`name` と `decl` の両方を
`RBS::DefinitionBuilder` と CRuby の実測値で照合しました。

```sh
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby script/single_entry.rb
```

[型パラメータの順序を入れ替える実験](GENERIC_READERS.md#reordering-the-two-type-parameters)
では、子クラスを一つ更新し忘れると、そのクラスだけで 2 件の返り値型が変わりました。
二つの型引数が同じ対照例では、更新しても省略しても結果はバイト単位で一致します。
[Lean](Rbs/ReaderSwap.lean) では、今回の型が保たれる条件と、記録された編集が
任意の型引数に対して型を保つ条件を分けて証明しました。

[編集前後のシグネチャを再検証する手順](GENERIC_READERS.md#rechecking-files-and-proof-scope)
では、ファイルだけから更新の有無を判別できないクラスを `ambiguous` に表示します。
操作記録も渡すと、指定した操作が任意の型引数について型を保つかも確認します。
[Lean で再検証できる証明ファイル](test/SingleEntryProof.lean) を収録しました。

[ソースの検査](GENERIC_READERS.md#checking-source-edits-one-site-at-a-time)
では、型引数の組とその前後の文字列を位置ごとに照合します。
その結果から得られる操作の組み合わせが、許容される編集をすべて列挙して
ファイル全体を比較した結果と一致することを Lean で証明しました。

## 読み取りメソッドはどのオブジェクトを返すか

[SingleEntry のコンストラクタ](ENTRY_CONSTRUCTION.md) は 3 個の必須キーワードを
受け取ります。`@name = name` を `@name = decl` に変えると、正しい入力でも
`name` が別のオブジェクトを返します。Lean で代入を辿り、全 6 通りの順序で
入力の型、オブジェクトの同一性、返り値の型を個別に照合しました。

代入を `@name = decl`、シグネチャを `name: D` に同時に変更すると、
返り値の型は合いますが、`name` が返すのは `decl` に渡した値です。
[代入と型引数を組み合わせた検査](ENTRY_CONSTRUCTION.md#when-a-type-check-misses-the-wrong-object)
では、オブジェクトの同一性、今回の型の一致、型パラメータの位置の一致を
それぞれ判定します。

[Class#update](ENTRY_CONSTRUCTION.md#omitted-keywords-and-explicit-nil)
では、キーワードの省略と明示的な `nil` を区別します。誤って元の位置情報を
渡しても、型検査と宣言の `==` では差が出ず、JSON に古い位置情報が残りました。
値の出所を全指定と全省略の 2 通りで確認すれば十分な条件を Lean で証明し、
CRuby では独立に全 128 通りを照合しました。

[RBS::Sorter](ENTRY_CONSTRUCTION.md#two-updates-in-rbssorter) は 3 種類の
宣言に対して `update` を 2 回呼びます。1 回目に古い配列を渡しても、最後の
返り値からは差が見えない場合があります。途中の結果も含めて正しい条件を
[Lean で再検証できる証明ファイル](test/Sorter.lean) に収め、原本と 3 つの
変更例で計 24 回の呼び出しの引数、受け手、返り値を追跡しました。

[クラスを入れ子にした例](ENTRY_CONSTRUCTION.md#when-the-next-array-depends-on-the-first-result)
では、2 回目の引数に元の子が残り、再帰呼び出しの結果が失われました。
メソッドが初めから `a, z` の順なら出力はバイト単位で一致し、`z, a` の順なら
差が出ます。この実測と、任意の純粋な後続計算で観測が一致する条件の証明を
分けて記録しました。

[途中の宣言を構築せず、再帰結果の配列を直接読む編集](ENTRY_CONSTRUCTION.md#removing-an-intermediate-declaration)
では、純粋な計算を仮定して最終フィールドの一致を証明しました。RBS 4.2.0 同梱の
シグネチャ 90 件で RBS と JSON が一致し、対象の宣言の構築は 952 回から 476 回に
減りました。サブクラスの初期化処理によっては、外部から見えるオブジェクトや
例外が変わります。残る 2 件は[変更前からクラス別名で失敗します](ENTRY_CONSTRUCTION.md#a-failure-in-the-unmodified-gem)。

[変更前のソーターに空配列を 1 個追加する実験](SORTER_BUCKETS.md)では、
全 92 件の書き出しと再解析に成功し、元から成功していた 90 件の RBS と JSON は
バイト単位で一致しました。[Lean で再検証できる証明ファイル](test/SorterLayout.lean)
は分類済みの入力列を扱います。その追加先と値が、実際の Ruby の分岐で選ばれる
追加先と値に一致することを仮定しています。

[Steep と Scarp の比較](SORTER_BUCKETS.md#what-steep-and-scarp-report)では、
両方が元のソーターの型アサーションに対して欠損をヒントとして報告しました。
既定の表示では見えません。同じハッシュを直接メソッドに渡すと既定でも
エラーになります。両者の[診断位置](test/method/sorter_diagnostics.tsv)も記録しました。

別の[再現実験](GENERIC_READERS.md)では、絵文字より後ろにある診断範囲を Steep 2.1.0 の言語サーバーで確認しました。
このセッションで LSP が既定とする位置の単位は UTF-16 ですが、サーバーは Unicode のスカラー値を数えた列位置を返します。
その列位置を UTF-16 として読むと、強調表示の両端が 1 文字分左にずれます。
ASCII だけの対照例では、どちらの単位でも同じ位置になります。

[別名の分類](SORTER_BUCKETS.md#which-alias-reaches-which-branch)では、Ruby の
分岐と RBS のクラス階層を照合しました。クラスとモジュールの別名は不足していた
配列に入り、メソッドの別名は別の分岐を通ります。同じ名前でもスコープや
インスタンスメソッドと特異メソッドの違いで型が変わる例を使い、書き出し後に
4 つのシグネチャを確認しました。

[属性の可視性を調べた例](SORTER_VISIBILITY.md)では、RBS 4.2.0 のソーターで
80 メソッド中 28 件の公開範囲が変わり、シグネチャの引数と返り値の型は
変わりませんでした。途中で可視性が失われる箇所と、Ruby で実際に呼び出せるかを
照合し、[Lean で再検証できる証明ファイル](test/SorterVisibility.lean) にまとめました。

[2 つの修正案](SORTER_VISIBILITY.md#comparing-two-local-edits)を比較しました。
途中の可視性を残すだけでは、元は公開されていた 8 メソッドが非公開になります。
クラス側の属性に明示指定がない場合の既定値も補正すると、検証した 80 件の
公開範囲が一致しました。
[Lean で再検証できる証明ファイル](test/VisibilityEdit.lean)では、対象の 3 か所を
変更する 8 通りのうち、任意の可視性指定の列に対して正しい条件を検証しています。

[出力先で不要な可視性指定だけを省く案](SORTER_VISIBILITY.md#emitting-only-necessary-modifiers)
では、並べ替えが成功した 90 ファイルのうち、元のソーターとの出力差が 67 件から
1 件に減りました。シグネチャ上の公開範囲と Ruby の実際の呼び出し可否の違い、
名前解決のため元の `use` を補った条件も記録しています。

[RBS 4.2.0 同梱のシグネチャで `use` を含む例](SORTER_USES.md)をソートすると、
`Comment` の参照先が `::Prism::Comment` から `::RBS::AST::Comment` に変わり、
ほかの 2 件では名前を解決できなくなりました。出力に `use` を残すと、3 件とも
元のメソッド型を保てました。Lean では、通常の名前探索の結果が変わらないとき、
明示的な `use` を省略しても参照先が変わらないための必要十分条件を示しました。

[`use Lib::*` が残っていても](SORTER_USES.md#when-the-directives-stay-unchanged)、
クラスの削除で `Gone?` の参照先が `::Lib::Gone?` から `::Gone?` に変わります。
後に書いた明示的な別名が優先される例と、型名だけ残って宣言が消える例も含め、
RBS 4.2.0 と 4.3.0 で各 10 通りを比べました。同じ宣言を参照できたのは各 3 通りです。
Lean では編集前後の名前探索と参照先の存在を検証します。

[`rbs validate` で 16 通りの編集を検査](SORTER_USES.md#what-validation-detects)すると、
RBS 4.2.0 で 9 通り、4.3.0 で 11 通りが通りました。参照先が同じで、残ったすべての
明示的な `use` の指す宣言が存在したのは、どちらも 3 通りです。後の別名で上書きされた
`use` が削除済みのクラスを指し続ける例も確認しました。

[`input.value&.size` を `Integer?` として返す例](SORTER_USES.md#following-the-result-into-a-client)では、
参照先のクラスが変わっても、Steep と Scarp が新たに警告したのは式の型が
`String?` に変わる場合だけでした。nil の扱いを含む 18 件で両検査器と Lean の判定が
一致しました。型が `Integer?` のままでも、CRuby では 7 を返す例と 11 を返す例があります。

[型パラメータに残る参照](TYPE_BOUNDS.md)も調べました。
`[X < Lib::Gone] () -> X?` では、通常の `each_type` が列挙するのは `X?` だけです。
`Lib::Gone` の宣言を削除しても、このメソッドを呼ぶ例で `rbs validate`、Steep、Scarp は
警告しませんでした。Lean では、どの宣言集合でも参照先の存在を確認するために
走査が拾うべき参照の条件を示しました。

[入れ子になった型の境界](TYPE_BOUNDS.md#nested-occurrences-in-a-bound)では、
削除対象の名前が 14 か所に現れました。直下の名前だけで拾えたのは 1 か所で、
子の型をたどると両版で 14 か所すべてを確認できました。Proc の引数と `self` に
同じ型が現れる例では、名前の個数だけでは分からない取り違えも位置の照合で検出しました。

[型パラメータの改名](TYPE_BOUNDS.md#renaming-a-variable-at-the-root)では、
両版で `[A, B < A]` を `P, Q` に改名すると `[P, Q < A]` と古い名前が残りました。
クラスの再オープンが失敗し、生成された `.new` のシグネチャでは上限がクラス側の
`A` を指す例もありました。別プロセスで境界の型全体に置換を適用すると、
15 件すべてで元の型パラメータを参照できました。

[型引数を明示した呼び出し](TYPE_BOUNDS.md#explicit-type-arguments-at-a-constructor-call)では、
`P` に `String` を指定しても、Steep は上限を `P` のまま比較していました。
比較に失敗して最後の引数型が `untyped` になり、`Float` を渡す例が両検査器の通常表示で
通りました。上限を直接 `String` と書いた場合は両方が検出しました。

[Steep を 4 通りの設定で実行](TYPE_BOUNDS.md#two-independent-stages)し、
上限の型変数を改名する処理と、上限に型引数を適用する処理を切り分けました。
型引数を適用すると `Float` の誤りを 4 件とも検出できましたが、
32 件のうち 4 件は元のシグネチャからの予測と異なりました。
改名も直すと 32 件すべてが一致しました。Lean では同名の型変数がある例で、
モデルの全入力について一致するには両方の処理が必要だと証明しました。

[先頭の型引数が上限に違反する場合](TYPE_BOUNDS.md#recovery-after-a-failed-first-bound)も
調べました。実験版の Steep では、先頭の型が `untyped` に置き換わると、
その型に依存する後続の比較が 6 件通りました。このうち 3 件は元の型引数では違反です。
Lean では、先頭の判定を保持する必要性と、後続の上限が固定なら独立に判定できることを
示しました。両検査器が受け入れた実装を CRuby で呼ぶと、通常表示で診断のない
4 件がメソッド内で例外になりました。

[同じシグネチャの 3 通りの実装](TYPE_BOUNDS.md#where-the-call-fails)で、
例外が起きる場所を比較しました。返す値に対してメソッド内でも `upcase` を呼ぶと、
8 件とも最終結果や例外の受け手は変わりませんでしたが、
4 件は呼び出し側が値を受け取る前に失敗しました。Lean では、値が届いたか、
どの操作で失敗したか、最終結果が一致したかを別々に判定します。

[RBS 本体の Array.try_convert](TYPE_BOUNDS.md#a-forward-reference-in-arraytry_convert)
には、後ろの型変数を先に参照する `[A < Array[U], U]` があります。
通常の呼び出しでは、入力に応じて 3 つのオーバーロードがそれぞれ選ばれました。
型引数を明示した場合は、後続の `U` も上限に適用する実験版の Steep で
4 件の戻り値が具体的な配列型になりました。Lean では任意の長さの配列について、
先頭の上限を満たす条件と、違反を示す反例の構成を証明しました。

[戻り値への追記](ARRAYS.md#appending-through-the-result-of-arraytry_convert)では、
型引数をすべて適用しても `Array[Integer | String]` への書き込みが許され、
共有する元の `Array[Integer]` に空文字が入りました。コピーに追記すると元の配列は
保たれます。Lean で、許された追記が常に元の型を保つための必要十分条件を証明し、
12 件の実行で追記後の両方の配列を検証しました。

## 編集前のすべての呼び出し側で引き続き使えるか

メソッドの宣言を固定し、編集前と編集後で引数式に付く型を指定します。

```sh
bundle exec ruby script/static_call.rb --edit Choice#pick test/method/choice.rbs 1 Integer
```

以前の宣言は `String` を約束していました。編集後に選ばれた宣言は整数の `0` を返すことを許します。
以前の戻り値型をそのまま要求する呼び出し側にはこの値を渡せません。
一方、`String | Integer` を受け取れる箇所では両方の型が通ります。
宣言の位置が変わっても、結果の型が同じか狭くなる場合には以前の要求が保たれます。

| 状態 | 終了コード | 意味 |
| --- | --- | --- |
| `preserved` | 0 | 以前の戻り値を受け取れるすべての型に編集後の戻り値も渡せます。 |
| `incompatible` | 1 | 編集後の戻り値に、以前の型に入らない反例があります。 |
| `lost_overload` | 1 | 編集後の引数に合う宣言がありません。 |
| `no_baseline` | 2 | 編集前の呼び出しが解決できず、維持すべき型を確定できません。 |
| `unsupported` | 2 | 入力が対象範囲外です。 |

JSONL モードの `--static-edit` には `id`、`method`、`before`、`after` を渡します。
`previous` と `selected` は編集前後に選んだ宣言の位置を 0 から数えたものです。
編集前に宣言を選べなければ編集後の検査は省略します。

[StaticEdit.preserves_iff](Rbs/StaticEdit.lean) は、編集前の戻り値型を基準にした判定が、モデル上のすべての呼び出し側を対象とした判定と同値であることを証明します。
`StaticEdit.distinguishing_consumer` は、編集前に宣言が決まっていた場合、`incompatible` と `lost_overload` のどちらでも影響を受ける呼び出し側が存在することを証明します。
実際にそのような呼び出し箇所があるか、編集が振る舞いを保つかは別の問題です。

## 共有するタプルの読み書き

`[Integer]` を `[Integer | String]` として渡すと、すべての要素をそのまま読めます。
しかし、受け取った側で位置 0 に空文字列を書き込むと、呼び出し元の整数という前提が崩れます。
観測用のバンドルで両方の条件を比較できます。

```sh
bundle exec ruby script/tuples.rb read '[Integer]' '[Integer | String]'
bundle exec ruby script/tuples.rb shared '[Integer]' '[Integer | String]'
```

2 番目の判定では、変更前の配列、書き込む位置、新しい値が反例として返ります。
[証明](Rbs/Tuple.lean)は固定長の配列と範囲内の代入を扱います。
[実験記録](TUPLES.md)では、対応する構文や JSON 形式と、両方の静的検査を通って実行時に失敗する Ruby コードを紹介しています。

## 配列への代入で nil が入るのはどんな場合か

呼び出し元と呼び出し先がともに `Array[Integer]` を使っていても、配列の末尾を飛び越えて代入すると、隙間に `nil` が入ることがあります。
比較用の bundle で次の例を実行します。

```sh
bundle exec ruby script/generic_array.rb assign 'Array[Integer]' 'Array[Integer]' 1
```

コマンドは反例を示し、終了コード 1 を返します。
`xs = []` から始めて `xs[1] = 1` を実行すると、配列は `[nil, 1]` になります。
事前に要素が 1 つ以上あることを確認しても、代入時までに空になれば隙間ができます。
たとえば、確認後に `xs.clear` を呼ぶと、先ほどの長さを前提にできません。

読み取り、末尾への追加、インデックスを指定した代入、配列の長さに関する証明の範囲は[配列の実験](ARRAYS.md)を参照してください。

## インデックスへの代入と安全呼び出しの評価順を保つ

`receiver()[index()] ||= rhs()` を展開するときは、レシーバーとインデックスを変数に保存すると、評価順を保ち、同じ式を二度実行せずに済みます。
Lean のモデルは、モデル化した例外も含めて結果と状態を検査します。
追加するローカル変数には未使用の名前を使い、比較する処理からその変数を観測できないことが前提です。

`receiver&.method(argument())` の引数を呼び出しの外に出すと、レシーバーが nil の場合にも引数を評価してしまうことがあります。
レシーバーを先に評価する順序を保った場合、このモデルで移動が許されるのは、省略されていた引数の評価が正常に終了し、観測できる状態を変えないときに限ります。
前提条件や RBS と Steep のソースを使った再現手順は[配列の実験](ARRAYS.md)を参照してください。

## ライセンス

[MIT](LICENSE)
