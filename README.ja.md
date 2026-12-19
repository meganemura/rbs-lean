# rbs-lean

rbs-lean は、Ruby の RBS 型を検査する Lean 4 製のツールです。
あるレコード型を別のレコード型の代わりに使える条件を証明し、使えない場合は反例を示します。
読み取り専用レコードの検査では、両方の型が同じキー集合を持つことを前提とし、キーがない場合と値が `nil` の場合を区別します。

開発の状況: Ruby の式の意味論と、条件付きの導出(名前のついた仮説のもとで成り立ち、仮説が反証されると取り下げられる型)のモデルは、今はそれを使うツールと一緒に [sigfactory](https://github.com/meganemura/sigfactory) の `verification/lean/` で開発しています。
ライブラリやアプリケーションを知らない部分は、他のツールからも使えるように、将来このリポジトリに移す予定です。

## ビルドと実行

リポジトリのルートで Lean 4.36.0 と Lake を使って実行します。
検査器に外部依存はありません。

```sh
lake build
echo '{"id":"example","source":{"required":false,"nullable":true},"target":{"required":true,"nullable":false}}' | .lake/build/bin/rbs-check
```

この問い合わせでは、代入元が許す空のレコード `{}` を代入先は受け入れません。
応答にその反例が含まれます。

```json
{"id":"example","ok":false,"failed":["missing_key","nil_value"],"witness":{}}
```

## リファクタリング前後の明示的な型引数を比べる

編集前後で同じ Ruby の呼び出しを対応づけたら、
`rbs-check --type-argument-pairs` に両方の観測結果を渡せます。

```sh
echo '{"id":"roundtrip","beforeCalls":["use","pick"],"afterCalls":["use","pick"],"links":[["use","use"],["pick","pick"]],"before":[["use",["Symbol"]],["pick",["String"]]],"after":[["pick",["String"]],["use",["Symbol"]]]}' | .lake/build/bin/rbs-check --type-argument-pairs
```

各プログラムは、自分が行う呼び出しを挙げます。
`links` は、一方の呼び出しがもう一方のどの呼び出しかを対応づけます。
各側は自分の呼び出しを一度ずつ報告します。
明示的な型引数がなければ、そのプログラムの観測として `null` を使います。
観測行が欠けていれば入力エラーになります。
プログラムが行う呼び出しを `links` から外すと `coverage` になります。
対応がそれらの呼び出しでなければ `correspondence` になります。
型引数が変わると `type_arguments` になり、両方の呼び出しを返します。
一つの呼び出しの中の型引数の順序は区別します。
あるプログラムで省かれた型引数は、別のプログラムの証拠にはなりません。

## 検査を再現する

Lean と Ruby を用意し、リポジトリのルートで `./script/check_core.sh` を実行すると、証明の監査と CLI のテストが走ります。
外部の検査器を使った再現手順には、[比較実験](docs/checker-comparison/README.ja.md#検査器の比較結果を再現する)を参照してください。

## 詳細資料

- [研究開発の目標](docs/goals.md)と[Lean 検証のためのスキル](.agents/skills/rbs-lean-verification/SKILL.md)
- [レコード型とスカラー型の検査](docs/records/README.ja.md)
- [Steep・Scarp・RBS::Test との比較](docs/checker-comparison/README.ja.md)
- [読み取りメソッドの型と enum の値](docs/reader-contracts/README.ja.md)
- [引数の対応付けとメソッドの型](docs/method-contracts/README.ja.md)
- [Ruby と RBS のソースを使った実験](docs/source-experiments/README.ja.md)
- [変更と評価順](docs/mutation/README.ja.md)

[計画](PLAN.md)と[実験記録](EXPERIMENTS.md)には、各検証の前提と結果を記録しています。

## ライセンス

[MIT](LICENSE)
