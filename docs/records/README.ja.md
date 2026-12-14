# レコード型とスカラー型の検査

[プロジェクト概要](../../README.ja.md)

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

各結果の適用範囲は[計画と実験の振り返り](../../PLAN.md)を参照してください。

## ビルドと実行

Lean 4.36.0 と Lake を使います。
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

[ScalarExpr.lean](../../Rbs/ScalarExpr.lean) では、すべての整数と文字列について、値が型に属する条件を定義しています。
代入元のリテラルはその値自体を検査します。
基本型なら、代入先のどの整数リテラルよりも絶対値が大きい整数か、どの文字列リテラルよりも長い文字列を選びます。
その値を受け入れられるのは、同じ種類の値をすべて含む基本型だけです。

`observations_iff` は、和型が入れ子の場合も含め、どの式でもこの有限回の検査で十分なことを証明します。
`checkSpec_iff` は判定と包含関係が同値であることを示します。
`witness_valid` は返された反例が代入元に属し、代入先に属さないことを保証します。
`witness_some_iff` はそのような値が存在するとき、かつそのときに限って反例が返ることを示します。
[テスト例](../../test/ScalarExpr.lean)には要素の並べ替えや重複、和型の入れ子、従来のレコード検査のサンプル値 `0` と `"s"` を含むリテラルがあります。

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

[Rbs.lean](../../Rbs.lean) の `Spec` は、受け入れるレコードの集合の包含関係で代入可能性を定義します。
`required_preserved`、`nullable_preserved`、`scalar_preserved` は、この定義からキーの有無、nil、スカラー型に関する制約を導きます。
`sample_accepts` は各フィールドがそのスカラー型のサンプル値を受け入れることを示します。
代入先もその値を受け入れた場合、代入元のほかの値から反例を探せる根拠を `ScalarExpr.probe_iff` が与えます。
`base_iff` は両側が基本型の場合に従来の判定と一致することを示します。
実行ファイルはフラグとスカラー型を直接検査します。
`checkSpec_iff` は受け入れる代入がちょうど `Spec` を満たすものであることを、`failure_iff` は各診断が対応する反例と一致することを証明します。

[Rbs/Multi.lean](../../Rbs/Multi.lean) では、レコードは各キーに観測結果を割り当てます。
`Multi.Spec` はレコード全体についての条件です。
`Multi.spec_perm` は対応付けたフィールドの順序が結果に影響しないことを示します。
`Multi.checkSpec_iff` はキーごとに独立して検査すればレコード全体の条件を判定できることを示します。
`Multi.failure_witness` は各フィールドの失敗からレコード全体の反例を作れることを証明します。
後者 2 つには、キーごとにフィールドの型の組が一意に決まるという `Multi.WellFormed` が必要です。

任意の組のリストに対しては、`Multi.verdict` が `Multi.validate` で整合性を確認します。
同じキーに矛盾する組があれば入力エラーになりますが、同一の組の繰り返しは整合性を損ないません。

CLI は両側のマップを別々にデコードして [`Alignment.verdict`](../../Rbs/Alignment.lean) を呼びます。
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

[監査スクリプト](../../script/Audit.lean)は、非公開の補助定義も含め、`Main` とインポートした `Rbs` モジュールのすべての宣言に `Lean.collectAxioms` を適用します。
許可する公理は `propext`、`Classical.choice`、`Quot.sound` だけです。
未証明の箇所があると `sorryAx` が入るため、監査は該当する宣言名を示して失敗します。
主要な判定と反例に関する定理が残っていることも確認します。
定理の主張が意図した仕様を表しているかどうかは、モデルを変更するときに人が確認してください。

[対応付けのテスト](../../test/Alignment.lean)では挿入順の変更、キーの削除、表記の変更を試します。
[検証のテスト](../../test/Validation.lean)では、代入元のすべてのレコードにあるキーを欠落と誤判定しかねない、矛盾する項目を作ります。
CLI のテストは Ruby の標準ライブラリを使い、キーが 1 つの代入全 64 通りと 2 つの代入全 4,096 通りを検査します。
さらに対照例 4 件（Integer の明示、欠落キーと必須の String の組み合わせ、キーが 5 つの例、引用符付きのキー）と不正な入力 22 件を検査します。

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

[Intersection.lean](../../Rbs/Intersection.lean) は、和型と交差型が入れ子でも、列挙された各リテラルと基本型ごとに列挙されていない値を 1 つずつ調べれば包含関係を判定できることを証明します。
値が型に属するかどうかは、基本型と列挙されたリテラルに等しいかどうかだけで決まります。
検査器は、対象の型が `Integer & String` に含まれれば空と判定します。
レコードのフィールドには引き続き、値を少なくとも 1 つ持つスカラー型が必要で、交差型は使えません。

生成した 324 件の呼び出しのうち、RBS::Test で 186 件の反例を確認しました。
Steep と Scarp はともに、モデルが受け入れた 33 件を拒否しました。
うち 20 件は代入元が空でした。
反例の縮小では両方の構文木からオペランドを削除して候補を再検査し、判定の食い違う方向と代入元が空かどうかを保ちます。
[単独で動く例](../../test/intersection)で最初の問い合わせを再現できます。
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
これは[キーが 1 つの場合の結果](../checker-comparison/README.ja.md#rbstest-で具体的な値を比較する)と整合します。
これらの件数は、型の代入可能性と個々の値が型に属するかどうかという異なる問いに対応します。
