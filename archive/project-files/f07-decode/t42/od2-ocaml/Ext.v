From BusyCoq Require Import OD2.
Require Import List NArith.
Import OD2.MO.
Require Extraction.
Extraction Language OCaml.
Set Extraction Output Directory "/tmp/bc/ex".
Extraction "od2.ml" stepFast initFastB.
