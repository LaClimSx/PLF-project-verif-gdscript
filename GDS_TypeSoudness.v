Require Import Type_System.
Require Import GDS_Inductive.

Lemma Progress: 
(*f ⊢ e: τ then either e is a value or there exists an e′ such that e → e*)
