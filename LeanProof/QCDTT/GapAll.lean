/-
  Supplementary verification modules for the paper/Lean alignment.
  Each module only adds new declarations on top of `LeanProof.QCDTT`; no existing
  declaration is changed. Configured as a library root in `lakefile.toml`.
-/
import LeanProof.QCDTT.Gap.T
import LeanProof.QCDTT.Gap.Gps
import LeanProof.QCDTT.Gap.Cr
import LeanProof.QCDTT.Gap.Small
import LeanProof.QCDTT.Gap.Cube
import LeanProof.QCDTT.Gap.Dir
import LeanProof.QCDTT.Gap.Lam
