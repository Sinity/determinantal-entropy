# Range two, taken from the public repository

Source: `public/determinantal-entropy`, commit `4694fc0240ae53c81e04f4023f42fbf6033786d6`,
directory `hard-core/lean`. 53 files, none edited by hand here:

* 38 are literal copies from `process34/`, `window34/`, `bounds/` and `renewal/Renewal/`.
* 7 are the files `Certificate34`, `Chunks`, `Data34`, `Fast`, `Kernel`, `Scan`, `Sound34` of
  `window34/`, specialized to the density 305026/843779 by the public `process34/prepare.py`.
* 8 are written by the public `bounds/generate.py` from `programs/lower/pair/witness.json`:
  `IntPanelAll`, `IntPanelData`, `IntPanelFrames`, `IntPanelRow0`, `IntPanelRows1To14`,
  `IntPanelRows15To28`, `ShiftData`, `ShiftPowers`.

`files.sha256` lists the digests. To reproduce the generated files at that commit:

```sh
python3 -I -B hard-core/lean/process34/prepare.py OUT/upper
cd COPY_OF_BOUNDS && python3 -I -B generate.py .../hard-core/programs/lower/pair/witness.json
```
