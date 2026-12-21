From BusyCoq Require Import PD.
Import PD.M244.
Require Extraction.
Extraction Language OCaml.
Set Extraction Output Directory "/tmp/bc/exp".
Extraction "pd.ml" stepFast initFastB.
