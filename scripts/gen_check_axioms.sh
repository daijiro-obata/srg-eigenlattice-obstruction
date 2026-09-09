#!/bin/sh
# 全公開定理の依存公理を検査するスクリプトを生成して実行する
{ echo "import SRGAll"
  grep -ho "^theorem no_srg[a-z_0-9]*" src/SRG_Instances.lean src/SRG_All.lean \
    | sed 's/^theorem /#print axioms SRGObstruction./'
} > scripts/check_axioms.lean
lake env lean scripts/check_axioms.lean
