# Steep・Scarp・RBS::Test との比較

[プロジェクト概要](../../README.ja.md)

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

[Values.lean](../../script/Values.lean) は、キーが 1 つのレコード型 8 種類について、それぞれ 4 つのレコードに対して `Accepts` を直接評価します。
Ruby 側はパースされたフィールドと省略可能かどうかを確認し、`RBS::Test::TypeCheck#value` を呼びます。
ここで調べるのは引数 1 つずつの適合性です。
Steep の実験では、ある型の引数をすべて別の型として安全に使えるかを調べます。

RBS::Test 4.2.0 はモデルが拒否するレコードを 8 件受け入れます。

| 条件 | シグネチャの例 | 引数の例 | 件数 |
| --- | --- | --- | --- |
| 省略可能なキーがあり、値のスカラー型が違う | `{ ?id: Integer }` | `{id: "s"}` | 4 |
| 省略可能で nil を許さないキーに nil を明示する | `{ ?id: Integer }` | `{id: nil}` | 2 |
| nil を許す必須キーがない | `{ id: Integer? }` | `{}` | 2 |

[Ruby の例](../../test/runtime/record.rb)は[実際の型定義](../../test/runtime/sig/record.rbs)を読み込み、`rbs/test/setup` を使います。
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

[算術演算だけの例](../../test/steep)は Lean に依存しません。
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
[基準データ](../../test/observations/baseline.rb)と外部の検査器の判定を 1 件ずつ照合するので、診断の総数が同じでも対象のケースが変われば検出できます。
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
