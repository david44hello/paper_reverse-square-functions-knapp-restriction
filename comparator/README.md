# Comparator Challenge

This directory holds the `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and `lakefile.toml` for checking the 31 mapped declarations of `ReverseSquareKnapp` against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

To run the comparison, stage a working directory containing `lean/ReverseSquareKnapp`, `lean/ReverseSquareKnapp.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, and the files from `comparator/` (`Challenge.lean`, `comparator.json`, `lakefile.toml`), then run from that staged directory:

```bash
lake comparator
lake comparator --paranoid
```

For an explicit configuration path, pass `--config comparator.json` (Lean 4.35 `lake comparator` takes no positional arguments).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
