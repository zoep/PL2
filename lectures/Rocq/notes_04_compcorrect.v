Parameter (Prog : Type)
  (Result : Type)
  (comp : Prog -> Prog)
  (sem : Prog -> Result -> Prop).


(* Forward simulation: every result of [p] is also a result of
   [comp p]. *)
Definition forward_sim :=
  forall p v, sem p v -> sem (comp p) v.

(* Backward simulation: every result of [comp p] is also a result of
   [p]. *)
Definition backward_sim :=
  forall p v, sem (comp p) v -> sem p v.

(* Definition: the transformation [comp] is correct if [p] and [comp p]
   have exactly the same results, i.e., if it is both a forward and a
   backward simulation. *)
Definition correct := forward_sim /\ backward_sim.

(* We assume that for the language in question if there is no result
   that the program evaluates then the program _diverges_ (i.e., loops
   infinitely).

   Note that, in general, it is not necessary: if there is no [x] such
   that [sem p x] the program may also be in a "stuck state".  *)
Definition div (p : Prog) := ~ exists x, sem p x.

(* Divergence preservation: if [p] diverges, then [comp p] diverges. *)
Definition div_preserved :=
  forall p, div p -> div (comp p).

(* Divergence reflection: if [comp p] diverges, then [p] diverges. *)
Definition div_reflected :=
  forall p, div (comp p) -> div p.

(* Backward simulation implies divergence preservation: if [comp p]
   evaluated to some [v], then [p] would also evaluate to [v]. *)
Theorem backward_sim_div_preserved :
  backward_sim -> div_preserved.
Proof.
  intros Hbwd p Hdiv [v Heval]. apply Hbwd in Heval. eauto.
Qed.

(* Symmetrically, forward simulation implies divergence reflection.
   Therefore, if [comp] is correct, [p] diverges if and only if
   [comp p] diverges. *)
Theorem forward_sim_div_reflected :
  forward_sim -> div_reflected.
Proof.
  intros Hfwd p Hdiv [v Heval]. apply Hfwd in Heval. eauto.
Qed.

(* Definition: [sem] is deterministic *)
Definition deterministic := forall x y z, sem x y -> sem x z -> y = z.

Axiom EM : forall P, P \/ ~ P.

(* If [sem] is deterministic, a forward simulation that also preserves
   divergence is a backward simulation. *)
Theorem det_forward_backward :
  deterministic -> forward_sim -> div_preserved -> backward_sim.
Proof.
  intros Hdet Hfwd Hdiv p v Heval.

  destruct (EM (exists v, sem p v)) as [[v' Hevalp] | Hnot].

  - assert (Heq : v = v').
    { apply Hfwd in Hevalp. eapply Hdet; eauto. }
    subst; eauto.

  - apply Hdiv in Hnot. exfalso; eauto.
Qed.

(* Symmetrically, a backward simulation that also reflects divergence
   is a forward simulation. *)
Theorem det_backward_forward :
  deterministic -> backward_sim -> div_reflected -> forward_sim.
Proof.
  intros Hdet Hbwd Hdiv p v Heval.

  destruct (EM (exists v, sem (comp p) v)) as [[v' Hevalc] | Hnot].

  - assert (Heq : v = v').
    { apply Hbwd in Hevalc. eapply Hdet; eauto. }
    subst; eauto.

  - apply Hdiv in Hnot. exfalso; eauto.
Qed.

(* Neither assumption of [det_forward_backward] can be dropped:

   - Without [div_preserved]: forward simulation says nothing about
     programs that diverge, so a transformation that maps a diverging
     program to one that evaluates to [0] can still be a forward
     simulation, but it is not a backward simulation.

   - Without [deterministic]: if [p] can evaluate to [0] or [1], and
     [comp p] can evaluate to [0], [1], or [2], then every result of [p]
     is a result of [comp p] and neither program diverges, but [comp p]
     has an extra result.

   Symmetric examples show the same for [det_backward_forward]. *)

(* To summarize: for a deterministic [sem], [comp] is correct if and
   only if it is a forward simulation that preserves divergence, or,
   equivalently, a backward simulation that reflects divergence. In
   particular, to show that [comp] is correct, it suffices to prove
   [forward_sim] and [div_preserved]. *)
Corollary det_correct_iff :
  deterministic ->
  (correct <-> forward_sim /\ div_preserved) /\
  (correct <-> backward_sim /\ div_reflected).
Proof.
  intros Hdet. split; split.
  - intros [Hfwd Hbwd]. split; eauto using backward_sim_div_preserved.
  - intros [Hfwd Hdiv]. split; eauto using det_forward_backward.
  - intros [Hfwd Hbwd]. split; eauto using forward_sim_div_reflected.
  - intros [Hbwd Hdiv]. split; eauto using det_backward_forward.
Qed.
