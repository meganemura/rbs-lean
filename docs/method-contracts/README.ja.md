# 引数の対応付けとメソッドの型

[プロジェクト概要](../../README.ja.md)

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

[Method.probes_iff](../../Rbs/Method.lean) は、引数と戻り値それぞれについて、`nil`、各リテラル、列挙外の整数と文字列を代表値にすれば全域を検査できることを示します。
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
[Method.of_perm](../../Rbs/Method.lean) は、結果の和を取るモデルで宣言順を入れ替えても置き換え可能であることを証明します。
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

[Method.trust_first_iff](../../Rbs/Method.lean) は、モデル上のすべての引数と引数を受け取る側の型について必要十分条件を証明します。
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
[StaticCall.choose_iff](../../Rbs/StaticCall.lean) はこの選択を、`literal_selection` はリテラル 1 つの型を与えた場合に値での選択と一致することを証明します。
`accepted_iff` は選択した宣言の戻り値がすべて呼び出し側の要求を満たすかを検証します。

[ローカル変数の導入・展開の実験](../../READER_DEMO.md#when-the-argument-moves-into-a-local)では、4 件の予測を実際の変更・ロールバックと比較しました。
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
[実際の編集](../../READER_DEMO.md#an-explicit-sink)でも両方向を照合しました。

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
[CRuby のテスト](../../test/method/origins.rb)ではオブジェクトの同一性を調べます。

JSONL の `--origins` に重複のない引数名、`[代入先, 代入元]` の列、最後に読む変数名の列を渡します。

```json
{"id":"save","parameters":["choice","sink","other"],"copies":[["saved","sink"],["sink","other"]],"reads":["saved","choice"]}
```

成功時の `positions` は 0 から数えた引数位置で、この例では `[1,0]` です。
未定義の変数を読むと、コピー先を使わない場合も `ok: false` と `failed: ["unbound"]` を返し、Ruby 側では対象外とします。
空の変数名や重複した引数名は入力エラーです。

[Origins.positions_iff](../../Rbs/Origins.lean) は、返した位置から初期値を読み取ると代入列の実行結果を再現でき、すべての初期値で再現できる位置列はこれに限ると証明します。
同じオブジェクトを複数の引数に渡す場合も含みます。
整数の代入の前には、分岐のないローカル変数のコピーだけを許します。
[タプルの転送](../../TUPLES.md)にもこの検査を使います。オブジェクト自体への変更は別途検証が必要です。

### 保存したレシーバーの展開で呼び出し先は変わるか

```sh
bundle exec ruby script/nested_call.rb --edit test/method/nested/aliases.rb test/method/nested/inlined.rb test/method/nested/aliases.rbs
```

外側と内側のレシーバーを Ruby の評価順に比べます。
この例では `changed`、終了コード 1 となり、反例は `[1,0]` から `[2,0]` への変化です。
外側の呼び出し先が第 2 引数から第 3 引数へ移ります。
両方に同一オブジェクトを渡すと差が隠れます。
[編集テスト](../../READER_DEMO.md#inlining-a-saved-receiver)では同じ型の別オブジェクトも使います。

`preserved`（終了コード 0）は、両側で参照先が確定し、任意の初期値でレシーバーの列が一致することを表します。
個別の型検査結果は `before` と `after` に残ります。両方とも型が通っても、参照先は変わることがあります。
対象メソッド、引数名、呼び出すメソッド名、整数値、引数式の種類が同じ場合に限り、対象外の入力は終了コード 2 とします。

JSONL の `--origin-edit` には `id`、`parameters`、`before`、`after` を渡し、後の 2 つに上記の `copies` と `reads` を指定します。
成功すると `positions` を返します。差があれば `failed: ["positions"]` と `witness` に編集前後の位置列が入ります。
どちらかで未定義の変数を読むと `failed: ["unbound"]` を返し、Ruby 側では対象外とします。
[OriginEdit.preserved_iff](../../Rbs/OriginEdit.lean) は全初期値についての同値性を証明し、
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

[検査と実編集の再現方法](../../BINDINGS.md)では、必須・任意の区別とキーワード名を Ruby と RBS の間で照合します。
[Lean の証明](../../Rbs/Binding.lean)は値に加え、引数を渡したか、省略して既定値を使ったかを区別します。
どちらも `nil` の場合も区別されます。
実行した 2 件の呼び出しに対応する引数の束縛だけを検証し、構文の読み取り、メソッド本体や戻り値は証明の対象外です。

## 位置引数とキーワード引数を受ける宣言を置き換えられるか

```sh
dir=test/method/binding
bundle exec ruby script/call_shape.rb Ticket#show "$dir/required_name.rbs" "$dir/ticket.rbs"
```

新しい宣言を先に渡します。省略できた `name:` を必須にすると、以前は有効だった `show("s")` が反例になります。
成功なら `substitutable` で終了コード 0、反例があれば `incompatible` で 1、対象外なら `unsupported` で 2 です。

[Lean の証明](../../Rbs/CallShape.lean)は、位置引数 1 個、キーワード引数 1 個の宣言について、以前の全呼び出しが引き続き通り、戻り値型の保証も維持されるかを判定します。
省略と `nil` は別々に扱います。
[実験](../../BINDINGS.md#compare-all-admitted-calls-across-two-signatures)では、同じ型を持つ 2 メソッドに `payable(200, tax: 20)` を渡すと 220 と 200 が返りました。
この比較は戻り値が型に入るかを扱い、計算結果の一致は保証しません。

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

[StaticEdit.preserves_iff](../../Rbs/StaticEdit.lean) は、編集前の戻り値型を基準にした判定が、モデル上のすべての呼び出し側を対象とした判定と同値であることを証明します。
`StaticEdit.distinguishing_consumer` は、編集前に宣言が決まっていた場合、`incompatible` と `lost_overload` のどちらでも影響を受ける呼び出し側が存在することを証明します。
実際にそのような呼び出し箇所があるか、編集が振る舞いを保つかは別の問題です。
