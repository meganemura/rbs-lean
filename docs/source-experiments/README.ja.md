# Ruby と RBS のソースを使った実験

[プロジェクト概要](../../README.ja.md)

## 同じ整数を計算するか

`Invoice#payable` は金額に `tax || 0` を加え、`Estimate#payable` は金額だけを返します。
[計算式の比較](../../ARITHMETIC.md)では、両方の RBS が受け取れる `payable(0, tax: 1)` を反例として生成します。
実際に CRuby でも戻り値は 1 と 0 でした。

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/arithmetic.rb Invoice#payable Estimate#payable "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

整数リテラル、位置引数、キーワード引数の `||` による整数へのフォールバック、加算を扱います。
[Lean](../../Rbs/Arithmetic.lean) で省略・明示的な nil・整数を区別した 5 入力での一致が、負の数を含む任意の整数での一致に必要十分だと証明しました。
Ruby と RBS の読み取りと組み込みの整数加算を前提とし、演算子の再定義や副作用は扱いません。

[Lean で再検証できる証明ファイル](../../test/Payable.lean)は、実際の `extract-local` によって
`tax || 0` を `surcharge` に切り出す前後で、シグネチャが許す全入力の計算結果が一致することを示します。
[入力ファイルとの照合手順](../../PROOF_FILES.md)も用意しています。
一方、`tax || 1` に変えると Steep と Scarp は通りますが、`payable(0)` の結果は 0 から 1 に変わります。

## 非負の入力に nil が返るか

`Discount#price` のシグネチャは `(Integer) -> Integer?` です。
[実装を検査する](../../PIECEWISE.md)と、元のメソッドは負の入力でのみ nil を返します。
最初の条件を `amount < 0` から `amount <= 0` に変えると、入力 0 が反例となり、戻り値が 0 から nil に変わります。

```sh
shop=../tydy/test/fixtures/shop
bundle exec ruby script/piecewise.rb Discount#price "$shop/lib/pricing.rb" "$shop/sig/pricing.rbs"
```

[Lean の証明](../../Rbs/Piecewise.lean)はゼロとの比較で分岐し、nil または整数の一次式を返すメソッドを対象にします。
`nil_signs` は nil を返す符号の集合、`nonnegative_safe` はすべての非負入力で整数を返すかを示します。
対象の実装が実際に呼び出され、整数演算が通常どおり動くことが前提です。

## サブクラスでも呼び出し側の条件は十分か

[呼び出し側](../../test/method/guarded/probe.rb) は負の入力で早期リターンし、
それ以外では `price(n).bit_length` を呼びます。[検査結果](../../PIECEWISE.md#does-the-caller-guard-cover-every-supplied-implementation)
を見ると、同じシグネチャでも `Discount#price(0)` は 0 を、
`Seasonal#price(0)` は nil を返します。`n <= 0` で早期リターンすれば、
どちらの実装でも呼び出しに到達した全整数について結果が Integer になることを
[Lean](../../Rbs/GuardedPrice.lean) で証明できます。実行時に選ばれる実装が
検査対象に含まれていることが前提です。

元の shop の実装で、負の入力を除いてから `saved = n`、`n = other` と
代入すると、[最初の条件](../../PIECEWISE.md#which-value-did-the-guard-check) は
`price(saved)` には有効です。`price(n)` は `n = 0, other = -1` で
nil を返します。[Lean](../../Rbs/GuardedCopies.lean) は代入を辿って
呼び出しに渡る値の由来を求め、失敗する場合は元の入力を構成します。

[受け手の代入](../../PIECEWISE.md#which-receiver-reaches-the-call) でも結果が変わります。
`saved = discount`、`discount = replacement` の後では、同じシグネチャでも
`saved.price(0)` は 0、`discount.price(0)` は nil を返します。
[Lean](../../Rbs/GuardedReceiver.lean) は各受け手の由来に応じて検査する実装を選びます。
検査から漏れたサブクラスで呼び出しが失敗する例も CRuby で確認できます。

[継承したメソッド](../../PIECEWISE.md#which-class-defines-an-inherited-method) では、
受け手が Holiday でも、ゼロで nil を返す実装は親の `Seasonal#price` です。
[Lean](../../Rbs/PriceLookup.lean) で、指定したクラスとその子孫のそれぞれについて
最も近い定義が選ばれることを証明しました。対象は入力した継承階層の範囲です。

## 同じ読み取りメソッドを継承すると返り値の型も同じか

[RBS 4.2.0 自身のシグネチャ](../../GENERIC_READERS.md) では、6 クラスが
`SingleEntry#name` を継承します。5 クラスでは `RBS::TypeName`、
`GlobalEntry` では `Symbol` を返します。[Lean](../../Rbs/GenericReader.lean)
で型変数に対応する型引数の選択を証明し、`name` と `decl` の両方を
`RBS::DefinitionBuilder` と CRuby の実測値で照合しました。

```sh
BUNDLE_GEMFILE="$PWD/test/observations/Gemfile" bundle exec ruby script/single_entry.rb
```

[型パラメータの順序を入れ替える実験](../../GENERIC_READERS.md#reordering-the-two-type-parameters)
では、子クラスを一つ更新し忘れると、そのクラスだけで 2 件の返り値型が変わりました。
二つの型引数が同じ対照例では、更新しても省略しても結果はバイト単位で一致します。
[Lean](../../Rbs/ReaderSwap.lean) では、今回の型が保たれる条件と、記録された編集が
任意の型引数に対して型を保つ条件を分けて証明しました。

[編集前後のシグネチャを再検証する手順](../../GENERIC_READERS.md#rechecking-files-and-proof-scope)
では、ファイルだけから更新の有無を判別できないクラスを `ambiguous` に表示します。
操作記録も渡すと、指定した操作が任意の型引数について型を保つかも確認します。
[Lean で再検証できる証明ファイル](../../test/SingleEntryProof.lean) を収録しました。

[ソースの検査](../../GENERIC_READERS.md#checking-source-edits-one-site-at-a-time)
では、型引数の組とその前後の文字列を位置ごとに照合します。
その結果から得られる操作の組み合わせが、許容される編集をすべて列挙して
ファイル全体を比較した結果と一致することを Lean で証明しました。

## 読み取りメソッドはどのオブジェクトを返すか

[SingleEntry のコンストラクタ](../../ENTRY_CONSTRUCTION.md) は 3 個の必須キーワードを
受け取ります。`@name = name` を `@name = decl` に変えると、正しい入力でも
`name` が別のオブジェクトを返します。Lean で代入を辿り、全 6 通りの順序で
入力の型、オブジェクトの同一性、返り値の型を個別に照合しました。

代入を `@name = decl`、シグネチャを `name: D` に同時に変更すると、
返り値の型は合いますが、`name` が返すのは `decl` に渡した値です。
[代入と型引数を組み合わせた検査](../../ENTRY_CONSTRUCTION.md#when-a-type-check-misses-the-wrong-object)
では、オブジェクトの同一性、今回の型の一致、型パラメータの位置の一致を
それぞれ判定します。

[Class#update](../../ENTRY_CONSTRUCTION.md#omitted-keywords-and-explicit-nil)
では、キーワードの省略と明示的な `nil` を区別します。誤って元の位置情報を
渡しても、型検査と宣言の `==` では差が出ず、JSON に古い位置情報が残りました。
値の出所を全指定と全省略の 2 通りで確認すれば十分な条件を Lean で証明し、
CRuby では独立に全 128 通りを照合しました。

[RBS::Sorter](../../ENTRY_CONSTRUCTION.md#two-updates-in-rbssorter) は 3 種類の
宣言に対して `update` を 2 回呼びます。1 回目に古い配列を渡しても、最後の
返り値からは差が見えない場合があります。途中の結果も含めて正しい条件を
[Lean で再検証できる証明ファイル](../../test/Sorter.lean) に収め、原本と 3 つの
変更例で計 24 回の呼び出しの引数、受け手、返り値を追跡しました。

[クラスを入れ子にした例](../../ENTRY_CONSTRUCTION.md#when-the-next-array-depends-on-the-first-result)
では、2 回目の引数に元の子が残り、再帰呼び出しの結果が失われました。
メソッドが初めから `a, z` の順なら出力はバイト単位で一致し、`z, a` の順なら
差が出ます。この実測と、任意の純粋な後続計算で観測が一致する条件の証明を
分けて記録しました。

[途中の宣言を構築せず、再帰結果の配列を直接読む編集](../../ENTRY_CONSTRUCTION.md#removing-an-intermediate-declaration)
では、純粋な計算を仮定して最終フィールドの一致を証明しました。RBS 4.2.0 同梱の
シグネチャ 90 件で RBS と JSON が一致し、対象の宣言の構築は 952 回から 476 回に
減りました。サブクラスの初期化処理によっては、外部から見えるオブジェクトや
例外が変わります。残る 2 件は[変更前からクラス別名で失敗します](../../ENTRY_CONSTRUCTION.md#a-failure-in-the-unmodified-gem)。

[変更前のソーターに空配列を 1 個追加する実験](../../SORTER_BUCKETS.md)では、
全 92 件の書き出しと再解析に成功し、元から成功していた 90 件の RBS と JSON は
バイト単位で一致しました。[Lean で再検証できる証明ファイル](../../test/SorterLayout.lean)
は分類済みの入力列を扱います。その追加先と値が、実際の Ruby の分岐で選ばれる
追加先と値に一致することを仮定しています。

[Steep と Scarp の比較](../../SORTER_BUCKETS.md#what-steep-and-scarp-report)では、
両方が元のソーターの型アサーションに対して欠損をヒントとして報告しました。
既定の表示では見えません。同じハッシュを直接メソッドに渡すと既定でも
エラーになります。両者の[診断位置](../../test/method/sorter_diagnostics.tsv)も記録しました。

別の[再現実験](../../GENERIC_READERS.md)では、絵文字より後ろにある診断範囲を Steep 2.1.0 の言語サーバーで確認しました。
このセッションで LSP が既定とする位置の単位は UTF-16 ですが、サーバーは Unicode のスカラー値を数えた列位置を返します。
その列位置を UTF-16 として読むと、強調表示の両端が 1 文字分左にずれます。
ASCII だけの対照例では、どちらの単位でも同じ位置になります。

[別名の分類](../../SORTER_BUCKETS.md#which-alias-reaches-which-branch)では、Ruby の
分岐と RBS のクラス階層を照合しました。クラスとモジュールの別名は不足していた
配列に入り、メソッドの別名は別の分岐を通ります。同じ名前でもスコープや
インスタンスメソッドと特異メソッドの違いで型が変わる例を使い、書き出し後に
4 つのシグネチャを確認しました。

[属性の可視性を調べた例](../../SORTER_VISIBILITY.md)では、RBS 4.2.0 のソーターで
80 メソッド中 28 件の公開範囲が変わり、シグネチャの引数と返り値の型は
変わりませんでした。途中で可視性が失われる箇所と、Ruby で実際に呼び出せるかを
照合し、[Lean で再検証できる証明ファイル](../../test/SorterVisibility.lean) にまとめました。

[2 つの修正案](../../SORTER_VISIBILITY.md#comparing-two-local-edits)を比較しました。
途中の可視性を残すだけでは、元は公開されていた 8 メソッドが非公開になります。
クラス側の属性に明示指定がない場合の既定値も補正すると、検証した 80 件の
公開範囲が一致しました。
[Lean で再検証できる証明ファイル](../../test/VisibilityEdit.lean)では、対象の 3 か所を
変更する 8 通りのうち、任意の可視性指定の列に対して正しい条件を検証しています。

[出力先で不要な可視性指定だけを省く案](../../SORTER_VISIBILITY.md#emitting-only-necessary-modifiers)
では、並べ替えが成功した 90 ファイルのうち、元のソーターとの出力差が 67 件から
1 件に減りました。シグネチャ上の公開範囲と Ruby の実際の呼び出し可否の違い、
名前解決のため元の `use` を補った条件も記録しています。

[RBS 4.2.0 同梱のシグネチャで `use` を含む例](../../SORTER_USES.md)をソートすると、
`Comment` の参照先が `::Prism::Comment` から `::RBS::AST::Comment` に変わり、
ほかの 2 件では名前を解決できなくなりました。出力に `use` を残すと、3 件とも
元のメソッド型を保てました。Lean では、通常の名前探索の結果が変わらないとき、
明示的な `use` を省略しても参照先が変わらないための必要十分条件を示しました。

[`use Lib::*` が残っていても](../../SORTER_USES.md#when-the-directives-stay-unchanged)、
クラスの削除で `Gone?` の参照先が `::Lib::Gone?` から `::Gone?` に変わります。
後に書いた明示的な別名が優先される例と、型名だけ残って宣言が消える例も含め、
RBS 4.2.0 と 4.3.0 で各 10 通りを比べました。同じ宣言を参照できたのは各 3 通りです。
Lean では編集前後の名前探索と参照先の存在を検証します。

[`rbs validate` で 16 通りの編集を検査](../../SORTER_USES.md#what-validation-detects)すると、
RBS 4.2.0 で 9 通り、4.3.0 で 11 通りが通りました。参照先が同じで、残ったすべての
明示的な `use` の指す宣言が存在したのは、どちらも 3 通りです。後の別名で上書きされた
`use` が削除済みのクラスを指し続ける例も確認しました。

[`input.value&.size` を `Integer?` として返す例](../../SORTER_USES.md#following-the-result-into-a-client)では、
参照先のクラスが変わっても、Steep と Scarp が新たに警告したのは式の型が
`String?` に変わる場合だけでした。nil の扱いを含む 18 件で両検査器と Lean の判定が
一致しました。型が `Integer?` のままでも、CRuby では 7 を返す例と 11 を返す例があります。

[型パラメータに残る参照](../../TYPE_BOUNDS.md)も調べました。
`[X < Lib::Gone] () -> X?` では、通常の `each_type` が列挙するのは `X?` だけです。
`Lib::Gone` の宣言を削除しても、このメソッドを呼ぶ例で `rbs validate`、Steep、Scarp は
警告しませんでした。Lean では、どの宣言集合でも参照先の存在を確認するために
走査が拾うべき参照の条件を示しました。

[入れ子になった型の境界](../../TYPE_BOUNDS.md#nested-occurrences-in-a-bound)では、
削除対象の名前が 14 か所に現れました。直下の名前だけで拾えたのは 1 か所で、
子の型をたどると両版で 14 か所すべてを確認できました。Proc の引数と `self` に
同じ型が現れる例では、名前の個数だけでは分からない取り違えも位置の照合で検出しました。

[型パラメータの改名](../../TYPE_BOUNDS.md#renaming-a-variable-at-the-root)では、
両版で `[A, B < A]` を `P, Q` に改名すると `[P, Q < A]` と古い名前が残りました。
クラスの再オープンが失敗し、生成された `.new` のシグネチャでは上限がクラス側の
`A` を指す例もありました。別プロセスで境界の型全体に置換を適用すると、
15 件すべてで元の型パラメータを参照できました。

[型引数を明示した呼び出し](../../TYPE_BOUNDS.md#explicit-type-arguments-at-a-constructor-call)では、
`P` に `String` を指定しても、Steep は上限を `P` のまま比較していました。
比較に失敗して最後の引数型が `untyped` になり、`Float` を渡す例が両検査器の通常表示で
通りました。上限を直接 `String` と書いた場合は両方が検出しました。

[Steep を 4 通りの設定で実行](../../TYPE_BOUNDS.md#two-independent-stages)し、
上限の型変数を改名する処理と、上限に型引数を適用する処理を切り分けました。
型引数を適用すると `Float` の誤りを 4 件とも検出できましたが、
32 件のうち 4 件は元のシグネチャからの予測と異なりました。
改名も直すと 32 件すべてが一致しました。Lean では同名の型変数がある例で、
モデルの全入力について一致するには両方の処理が必要だと証明しました。

[先頭の型引数が上限に違反する場合](../../TYPE_BOUNDS.md#recovery-after-a-failed-first-bound)も
調べました。実験版の Steep では、先頭の型が `untyped` に置き換わると、
その型に依存する後続の比較が 6 件通りました。このうち 3 件は元の型引数では違反です。
Lean では、先頭の判定を保持する必要性と、後続の上限が固定なら独立に判定できることを
示しました。両検査器が受け入れた実装を CRuby で呼ぶと、通常表示で診断のない
4 件がメソッド内で例外になりました。

[同じシグネチャの 3 通りの実装](../../TYPE_BOUNDS.md#where-the-call-fails)で、
例外が起きる場所を比較しました。返す値に対してメソッド内でも `upcase` を呼ぶと、
8 件とも最終結果や例外の受け手は変わりませんでしたが、
4 件は呼び出し側が値を受け取る前に失敗しました。Lean では、値が届いたか、
どの操作で失敗したか、最終結果が一致したかを別々に判定します。

[RBS 本体の Array.try_convert](../../TYPE_BOUNDS.md#a-forward-reference-in-arraytry_convert)
には、後ろの型変数を先に参照する `[A < Array[U], U]` があります。
通常の呼び出しでは、入力に応じて 3 つのオーバーロードがそれぞれ選ばれました。
型引数を明示した場合は、後続の `U` も上限に適用する実験版の Steep で
4 件の戻り値が具体的な配列型になりました。Lean では任意の長さの配列について、
先頭の上限を満たす条件と、違反を示す反例の構成を証明しました。

[戻り値への追記](../../ARRAYS.md#appending-through-the-result-of-arraytry_convert)では、
型引数をすべて適用しても `Array[Integer | String]` への書き込みが許され、
共有する元の `Array[Integer]` に空文字が入りました。コピーに追記すると元の配列は
保たれます。Lean で、許された追記が常に元の型を保つための必要十分条件を証明し、
12 件の実行で追記後の両方の配列を検証しました。

[`Hash.try_convert` の型引数を括った例](../../TYPE_BOUNDS.md#reading-an-explicit-type-argument-list)では、
先頭の型全体を括った 4 件で Steep が後続の型を読み取れず、文字列への
`bit_length` 呼び出しを両検査器が見逃しました。Lean で、各型の報告された
終了位置から区切りを探して型引数をすべて読み取れる条件を証明しました。

[別プロセスでの Steep の比較](../../TYPE_BOUNDS.md#rechecking-argument-spans-in-the-original-buffer)では、
型引数の列を一度に読み、元のソースの各範囲を再解析しました。
実験版は元の処理で見逃した 6 件を含む 14 件の呼び出しエラーを検出しました。
絵文字とカンマを含む文字列リテラルも扱い、52 件の文字範囲を Lean で検証しました。

[明示型引数を受け取る呼び出し](../../TYPE_BOUNDS.md#which-call-owns-an-explicit-type-argument-comment)では、
同梱ソース中の44件について、コメントを受け取るメソッド名と位置を比較しました。
RBS::Buffer#lines の整形で、コメントがどの呼び出しにも付かなくなる場合と、外側の呼び出しに移る場合がありました。
Lean で呼び出し先の列を比較し、通常のセレクター規則と異なる4件も記録しました。

[ファクトリー呼び出しの明示型引数](../../TYPE_BOUNDS.md#factory-call-arguments-and-explicit-annotations)では、
`Data.define` と `Struct.new` の引数の中間行と末尾の行を比較しました。
同梱コードのフィールド宣言を整形し直すと、同じコメントでも、両検査器が見落とす場合と、型の不一致を報告する場合がありました。
渡した Ruby ブロックの本体は、この引数の範囲に含まれません。

[宣言ヘッダーの明示型引数](../../TYPE_BOUNDS.md#explicit-annotations-around-ruby-declarations)では、
クラスヘッダー全体の除外と、メソッド引数の末尾行だけの除外を比較しました。
`RBS::Types::Variable#free_variables` の既定値を整形し直すと、両検査器が診断を出さず CRuby の結果も同じままで、Set コンストラクターの型が変わりました。

[補間内の明示型引数](../../TYPE_BOUNDS.md#explicit-annotations-inside-interpolated-strings)では、
補間を囲む範囲を6件で比較しました。
RBS の使用法表示をヒアドキュメントから引用符付き文字列に変えると、同じコメントが join の型引数として読まれました。
CRuby の出力は同じで、両検査器がヒントを出したのは引用符付きの版だけです。

[呼び出しと型引数の組](../../TYPE_BOUNDS.md#comparing-calls-with-their-resolved-type-arguments)では、
各呼び出しに、型エイリアスを展開した順序付きの型引数を対応付けました。
呼び出しと型引数の列を別々に比較すると、対応の入れ替わりを見逃します。
型エイリアスの完全修飾名が同じまま、展開後の型が変わる例も確認しました。
Lean は対応が変わった呼び出しを示し、同じ識別子が重複した場合は曖昧と判定します。

[編集前後の呼び出し位置](../../TYPE_BOUNDS.md#transporting-a-call-selector-through-a-replacement)では、
`RBS::Buffer#lines` の未変更のバイト範囲から、元の `map` を整形後も追跡しました。
同名の呼び出しを追加しても元の呼び出しを特定でき、明示型引数が外れる整形を Lean で区別しました。

[ファクトリー呼び出しに付く型注釈の優先順位](../../TYPE_BOUNDS.md#outer-annotations-can-change-the-factory-mask)では、
開始行の明示型引数と末尾行の型アサーションを、ブロックの有無ごとに比較しました。
外側の呼び出しに注釈が構文上付いても、Steep がメソッドの型検査でその型引数を読まない場合がありました。

[Array#map の型適用](../../TYPE_BOUNDS.md#an-unchanged-explicit-argument-can-specialize-a-different-block)では、
明示型引数と戻り型を保ったまま、受け手のシグネチャを変えて比較しました。
型適用後のブロック引数型が変わり、RBS::Test は実際のバッファに対して変更後のシグネチャを拒否しました。

[CRLFと型引数コメントの位置](../../TYPE_BOUNDS.md#lifting-type-argument-comment-positions-across-crlf)では、
パーサーの正規化後の文字位置と、原文の文字位置・バイト位置を比較しました。
原文の範囲に変換すると型引数コメントを復元でき、Lean は変換を省いた位置を拒否します。

[CRLF の型検査の再生](../../TYPE_BOUNDS.md#lifting-a-crlf-annotation-through-method-checking)では、
補正した位置情報を Steep に渡し、LF版と同じ呼び出しへの付与・型引数・診断位置になることを確認しました。

[複数のCRLFコメント](../../TYPE_BOUNDS.md#lifting-multiple-annotations-without-conflating-shared-reads)では、
同じ型引数コメントを使う二つの呼び出しと、値式の型アサーションをそれぞれ照合しました。
診断が同じでも、型引数の読取りが一つ欠けたことを Lean で検出しました。

[型アサーションを含む抽出](../../TYPE_BOUNDS.md#the-value-type-after-extracting-an-asserted-argument)では、
Tydyの二つの実出力から、利用側の呼び出しと配列を生成する式の型を別々に比較しました。
利用側の型が同じでも、生成式の型の差は後から文字列を追加すると両検査器の診断に現れました。

[ローカル変数への抽出と期待型](../../TYPE_BOUNDS.md#expected-types-and-empty-arrays-in-extract-local)では、
空配列の要素型が呼び出しの文脈から得られる場合と、得られない場合を比較しました。
空の実行結果だけでは、それぞれの要素型の違いを判別できません。

[ネストした呼び出しの明示型引数](../../TYPE_BOUNDS.md#explicit-array-arguments-in-a-nested-identity-call)では、
`id` の明示型引数が、適用後のメソッド型と内側の空配列の推論型にどう反映されるかを照合しました。

[ネストしたジェネリック呼び出し](../../TYPE_BOUNDS.md#a-nested-generic-call-can-interrupt-contextual-typing)では、
外側の明示型引数で外側のメソッド型が決まっても、内側の空配列は `untyped` のままになることを確認しました。

[String の添字アクセスとオーバーロード](../../TYPE_BOUNDS.md#equal-result-types-can-hide-different-string-indexing-overloads)では、
同じ戻り型を持つ別の宣言を比較しました。混合した引数型では添字アクセスの選択だけが失敗し、外側の map の明示型引数と戻り型は保たれました。

[添字アクセスの引数の抽出](../../TYPE_BOUNDS.md#string-indexing-overloads-across-a-real-extraction)では、
実際の Tydy の編集を再生し、未変更の角括弧を通じて同じ呼び出しを対応付けました。
抽出後の引数を変えると、戻り型が同じまま選ばれる宣言と実行値が変わりました。

[レシーバと添字の評価順](../../TYPE_BOUNDS.md#receiver-evaluation-can-affect-an-extracted-index)では、
副作用のあるレシーバがある抽出を Tydy が拒否することを確認しました。
強制的に抽出すると、同じオーバーロードが選ばれても評価順と戻り値が変わります。

[定数を直接指定した場合の定義位置](../../TYPE_BOUNDS.md#direct-constant-declaration-locations)では、
指定したクラスやモジュールの定義を、同名の別の定義と区別します。
その定義が編集後も元の位置にあるかを検証します。
