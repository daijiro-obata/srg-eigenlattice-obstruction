# スクリプト

| ファイル | 用途 |
|---|---|
| `gen37.py` | `data/inst_data.json` から `src/SRG_Instances.lean` を生成する |
| `gen_check_axioms.sh` | 全公開定理の依存公理を検査する（生成 + 実行） |
| `check_axioms.lean` | 上の生成物。単体でも `lake env lean` で実行できる |

## インスタンスの再生成

```sh
python3 scripts/gen37.py data/inst_data.json > src/SRG_Instances.lean
lake build
```

現行の `src/SRG_Instances.lean` はこのコマンドの出力とバイト単位で一致する。

生成規則で注意が要るのは `rw` の回数で、`Nat.primeFactors_mul` は
素因数の総数 − 1 回、`Nat.Prime.primeFactors` は**相異なる**素数の個数だけ
必要になる（`rw` が同一パターンを一括置換するため）。
`factorization` 側も同じ。

## 公理検査

```sh
sh scripts/gen_check_axioms.sh
```

75 定理すべてが `[propext, Classical.choice, Quot.sound]` を返すことを確認する。
異常だけを見るには

```sh
sh scripts/gen_check_axioms.sh | grep -v "propext, Classical.choice, Quot.sound"
```
