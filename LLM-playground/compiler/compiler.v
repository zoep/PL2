(** * A Verified Compiler from Imp to a Stack Machine *)

(** We compile Imp ([notes_03_imp.v]) to the code of a small stack machine, and
    we prove the compiler correct in the sense of [notes_04_compcorrect.v]: a
    program terminates in a final state [st'] if and only if its compiled code
    does.

    The compiler fits in a page. Most of the work goes into one direction of the
    proof: the compiled code must not do anything that the program does not do.
    In particular, the compiled code of a program that runs forever must not
    terminate. *)

From Stdlib Require Import Lists.List Bool Arith Lia.
Import ListNotations.

(** We import only the type [string] and the notation for string
    literals: all of [Strings.String] would hide [length] on lists
    behind [String.length]. *)

From Stdlib Require Import Strings.String(string).
Import (notations) Stdlib.Strings.String.

From PL2 Require Import notes_03_imp.

(** [notes_03_imp] opens [string_scope], where [++] is string
    concatenation. We want [++] on lists. *)

Open Scope list_scope.


(** ** The Stack Machine *)

(** The instructions of the machine: *)

Inductive instr : Type :=
| Ipush (n : nat)             (* push [n] *)
| Iload (x : string)          (* push the value of [x] *)
| Istore (x : string)         (* pop a value and assign it to [x] *)
| Iadd                        (* pop [n2], pop [n1], push [n1 + n2] *)
| Isub                        (* pop [n2], pop [n1], push [n1 - n2] *)
| Imul                        (* pop [n2], pop [n1], push [n1 * n2] *)
| Ijmp (k : nat)              (* jump forward: [pc := pc + 1 + k] *)
| Ijmpb (k : nat)             (* jump backward: [pc := pc + 1 - k] *)
| Ibeq (b : bool) (k : nat)   (* pop [n2], pop [n1], and jump forward
                                 if [(n1 =? n2) = b] *)
| Ible (b : bool) (k : nat)   (* the same, if [(n1 <=? n2) = b] *)
| Iblt (b : bool) (k : nat).  (* the same, if [(n1 <? n2) = b] *)

(** Jumps are relative to the next instruction: [Ijmp k] skips the next
    [k] instructions. Relative jumps make code relocatable: the code of
    a command works wherever we put it. [Ibeq true k] jumps if the two
    numbers are equal, and [Ibeq false k] if they are not.

    Machine code is a list of instructions, and the state of the machine,
    called a _configuration_, has three parts:

    - the program counter: the position of the next instruction,

    - the stack, and

    - the store, which maps variables to their values, as in Imp. *)

Definition code : Type := list instr.

Definition config : Type := (nat * list nat * imp_state)%type.

Definition pc_of (cfg : config) : nat := let '(pc, _, _) := cfg in pc.

(** Executing an instruction gives the next configuration, or [None] if
    the stack does not have enough values. *)

Definition exec (i : instr) (cfg : config) : option config :=
  let '(pc, stk, st) := cfg in
  match i, stk with
  | Ipush n, _ => Some (pc + 1, n :: stk, st)
  | Iload x, _ => Some (pc + 1, st x :: stk, st)
  | Istore x, n :: stk' => Some (pc + 1, stk', (x !-> n; st))
  | Iadd, n2 :: n1 :: stk' => Some (pc + 1, n1 + n2 :: stk', st)
  | Isub, n2 :: n1 :: stk' => Some (pc + 1, n1 - n2 :: stk', st)
  | Imul, n2 :: n1 :: stk' => Some (pc + 1, n1 * n2 :: stk', st)
  | Ijmp k, _ => Some (pc + 1 + k, stk, st)
  | Ijmpb k, _ => Some (pc + 1 - k, stk, st)
  | Ibeq b k, n2 :: n1 :: stk' =>
      Some (if Bool.eqb (n1 =? n2) b then pc + 1 + k else pc + 1, stk', st)
  | Ible b k, n2 :: n1 :: stk' =>
      Some (if Bool.eqb (n1 <=? n2) b then pc + 1 + k else pc + 1, stk', st)
  | Iblt b k, n2 :: n1 :: stk' =>
      Some (if Bool.eqb (n1 <? n2) b then pc + 1 + k else pc + 1, stk', st)
  | _, _ => None
  end.

(** A step of the machine executes the instruction at the program
    counter. If the program counter is outside of the code, there is no
    step: the machine has stopped. *)

Definition step (C : code) (cfg : config) : option config :=
  match nth_error C (pc_of cfg) with
  | Some i => exec i cfg
  | None => None
  end.

(** The machine is deterministic, so we defined [step] as a function. To
    talk about runs of the machine, we view it as a relation and take its
    reflexive transitive closure [multi] from [notes_03_imp]. *)

Definition mstep (C : code) : relation config :=
  fun cfg cfg' => step C cfg = Some cfg'.

(** Code [C] _terminates_ in store [st'], starting from store [st], if it
    runs from the first instruction with an empty stack to the end of the
    code with an empty stack. *)

Definition terminates (C : code) (st st' : imp_state) : Prop :=
  multi (mstep C) (0, [], st) (length C, [], st').

(** To run code, we iterate [step], with fuel as in [cinterp]. *)

Fixpoint run (fuel : nat) (C : code) (cfg : config) : config :=
  match fuel with
  | O => cfg
  | S fuel' =>
      match step C cfg with
      | Some cfg' => run fuel' C cfg'
      | None => cfg
      end
  end.


(** ** The Compiler *)

(** *** Arithmetic Expressions *)

(** The code of an arithmetic expression pushes its value on the stack:
    it is the expression in postfix notation (reverse Polish notation).
    The code of [a1 + a2] computes [a1], then [a2], and adds them. *)

Fixpoint compile_aexp (a : aexp) : code :=
  match a with
  | ANum n => [Ipush n]
  | AId x => [Iload x]
  | APlus a1 a2 => compile_aexp a1 ++ compile_aexp a2 ++ [Iadd]
  | AMinus a1 a2 => compile_aexp a1 ++ compile_aexp a2 ++ [Isub]
  | AMult a1 a2 => compile_aexp a1 ++ compile_aexp a2 ++ [Imul]
  end.

Compute compile_aexp <{ X * (Y + 2) }>.

(** Prints: [= [Iload "X"; Iload "Y"; Ipush 2; Iadd; Imul] : code] *)


(** *** Boolean Expressions *)

(** We use boolean expressions to decide where to go next, so their code
    does not push a boolean value: it jumps. The code
    [compile_bexp b cond ofs] jumps forward [ofs] instructions from its
    end if [b] evaluates to [cond], and continues after its end
    otherwise. *)

Fixpoint compile_bexp (b : bexp) (cond : bool) (ofs : nat) : code :=
  match b with
  | BTrue => if cond then [Ijmp ofs] else []
  | BFalse => if cond then [] else [Ijmp ofs]
  | BEq a1 a2 => compile_aexp a1 ++ compile_aexp a2 ++ [Ibeq cond ofs]
  | BLe a1 a2 => compile_aexp a1 ++ compile_aexp a2 ++ [Ible cond ofs]
  | BLt a1 a2 => compile_aexp a1 ++ compile_aexp a2 ++ [Iblt cond ofs]
  | BNot b1 => compile_bexp b1 (negb cond) ofs
  | BAnd b1 b2 =>
      (* If [b1] is false, so is [b1 && b2]: jump to the target if
         [cond = false], and over the code of [b2] otherwise. *)
      let code2 := compile_bexp b2 cond ofs in
      let code1 := compile_bexp b1 false
                     (if cond then length code2 else length code2 + ofs) in
      code1 ++ code2
  | BOr b1 b2 =>
      (* Symmetrically: if [b1] is true, so is [b1 || b2]. *)
      let code2 := compile_bexp b2 cond ofs in
      let code1 := compile_bexp b1 true
                     (if cond then length code2 + ofs else length code2) in
      code1 ++ code2
  end.


(** *** Commands *)

(** The code of a command runs the command, and then continues after its
    end. Conditionals and loops are laid out as follows (the arrows are
    jumps):

<<
      if b then c1 else c2                while b do c

         code of b  ---------+         +--> code of b  --------+
         code of c1          |         |    code of c          |
         Ijmp  ----------+   |         +--- Ijmpb              |
         code of c2  <---|---+                                 |
                     <---+                  <------------------+
>>

    In both cases, the code of [b] jumps when [b] is false. *)

Fixpoint compile_com (c : com) : code :=
  match c with
  | CSkip => []
  | CAsgn x a => compile_aexp a ++ [Istore x]
  | CSeq c1 c2 => compile_com c1 ++ compile_com c2
  | CIf b c1 c2 =>
      let code1 := compile_com c1 in
      let code2 := compile_com c2 in
      compile_bexp b false (length code1 + 1)
        ++ code1 ++ [Ijmp (length code2)] ++ code2
  | CWhile b c1 =>
      let body := compile_com c1 in
      let test := compile_bexp b false (length body + 1) in
      test ++ body ++ [Ijmpb (length test + length body + 1)]
  end.

Definition compile (c : com) : code := compile_com c.

(** [&&] is short-circuiting: if [X <= Y] is false, the following code
    jumps to the [else] branch without testing [Y <= Z]. *)

Compute compile <{ if X <= Y && Y <= Z then RES := 1 else RES := 0 end }>.

(** Prints:
<<
     = [Iload "X"; Iload "Y"; Ible false 6;
        Iload "Y"; Iload "Z"; Ible false 3;
        Ipush 1; Istore "RES"; Ijmp 2;
        Ipush 0; Istore "RES"]
>>
    Let's compile [pow] from [notes_03_imp] and run it. *)

Compute compile (pow 2 10).

(** Prints (with positions added):
<<
     = [Ipush 1; Istore "RES"; Ipush 10; Istore "Z"; Ipush 2; Istore "X";
        Iload "Z"; Ipush 0; Ibeq true 9;               (*  6: Z <> 0 ?  *)
        Iload "X"; Iload "RES"; Imul; Istore "RES";    (*  9: the body *)
        Iload "Z"; Ipush 1; Isub; Istore "Z";
        Ijmpb 12]                                      (* 17: go to 6  *)
>>
    The test [Z <> 0], that is [~ (Z = 0)], jumps out of the loop to
    position [8 + 1 + 9 = 18], the end of the code, if [Z = 0].

    The machine stops after 129 steps. ([vm_compute] evaluates them
    instantly; [reflexivity] alone takes more than five minutes.) *)

Example run_pow :
  let '(pc, stk, st) := run 200 (compile (pow 2 10)) (0, [], (_ !-> 0)) in
  (pc, stk, st RES) = (18, [], 1024).
Proof. vm_compute. reflexivity. Qed.


(** ** Correctness *)

(** We will prove that [c] terminates in [st'] if and only if
    [compile c] does:

    [st =[ c ]=> st'  <->  terminates (compile c) st st']

    - (->) is _forward simulation_: the compiled code can do what the
      program does. We prove it by induction on the derivation of
      [st =[ c ]=> st'].

    - (<-) is _backward simulation_: the compiled code can only do what
      the program does. This time we have no derivation to do induction
      on: we have to build one from a run of the machine. We do
      induction on [c] and, for loops, on the number of steps of the
      run.

    Since the machine is deterministic, the argument of
    [det_forward_backward] in [notes_04_compcorrect] shows that it would
    suffice to prove forward simulation and divergence preservation. But
    with "diverges" meaning "has no final state", divergence preservation
    says that if [compile c] terminates, then [c] cannot fail to
    terminate. Proving this takes the same analysis of runs of the
    machine as backward simulation, so we prove backward simulation
    directly. *)


(** *** Code Fragments *)

(** The code of [c1; c2] consists of the code of [c1] followed by the
    code of [c2], and so on. [code_at C pc P] says that the code [C]
    contains the fragment [P] at position [pc]. *)

Definition code_at (C : code) (pc : nat) (P : code) : Prop :=
  exists C1 C2, C = C1 ++ P ++ C2 /\ length C1 = pc.

Lemma code_at_app : forall C pc P1 P2,
  code_at C pc (P1 ++ P2) ->
  code_at C pc P1 /\ code_at C (pc + length P1) P2.
Proof.
  intros C pc P1 P2 [C1 [C2 [-> <-]]]. split.
  - exists C1, (P2 ++ C2). rewrite <- app_assoc. split; reflexivity.
  - exists (C1 ++ P1), C2. rewrite <- !app_assoc, length_app.
    split; reflexivity.
Qed.

Lemma code_at_cons : forall C pc i P,
  code_at C pc (i :: P) ->
  nth_error C pc = Some i /\ code_at C (pc + 1) P.
Proof.
  intros C pc i P [C1 [C2 [-> <-]]]. split.
  - rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - exists (C1 ++ [i]), C2. rewrite <- app_assoc, length_app.
    split; reflexivity.
Qed.

Lemma code_at_whole : forall C, code_at C 0 C.
Proof. intros C. exists [], []. rewrite app_nil_r. split; reflexivity. Qed.

(** *** Proof Automation *)

(** Following the machine through compiled code involves a lot of
    arithmetic on positions. We automate it with a few tactics, so that
    the proofs only say which code runs.

    [split_code] splits every hypothesis [code_at C pc (P1 ++ P2)] or
    [code_at C pc (i :: P)] into facts about the parts. *)

Ltac split_code :=
  repeat match goal with
  | H : code_at _ _ (_ ++ _) |- _ => apply code_at_app in H as [? ?]
  | H : code_at _ _ (_ :: _) |- _ => apply code_at_cons in H as [? ?]
  end.

(** [prep] simplifies the goal and the hypotheses, and splits the code. *)

Ltac prep := simpl in *; rewrite ?length_app in *; simpl in *; split_code.

(** [code_tac] proves [code_at C pc P] or [nth_error C pc = Some i] from a
    hypothesis that says the same for a position equal to [pc] by
    [lia]. *)

Lemma code_at_shift : forall C pc pc' P,
  code_at C pc P -> pc = pc' -> code_at C pc' P.
Proof. intros; subst; assumption. Qed.

Lemma nth_error_shift : forall C pc pc' (i : instr),
  nth_error C pc = Some i -> pc = pc' -> nth_error C pc' = Some i.
Proof. intros; subst; assumption. Qed.

Ltac code_tac :=
  match goal with
  | H : code_at ?C _ _ |- code_at ?C _ _ =>
      eapply code_at_shift; [ exact H | lia ]
  | H : nth_error ?C _ = Some _ |- nth_error ?C _ = Some _ =>
      eapply nth_error_shift; [ exact H | lia ]
  end.


(** *** Forward Simulation *)

Lemma step_at : forall C pc stk st i cfg',
  nth_error C pc = Some i ->
  exec i (pc, stk, st) = Some cfg' ->
  mstep C (pc, stk, st) cfg'.
Proof.
  intros C pc stk st i cfg' Hi Hexec. unfold mstep, step. simpl.
  rewrite Hi. exact Hexec.
Qed.

Lemma multi_refl_pc : forall C pc pc' stk st,
  pc = pc' -> multi (mstep C) (pc, stk, st) (pc', stk, st).
Proof. intros; subst; apply multi_refl. Qed.

(** We build runs with three tactics:

    - [fapply L] runs a code fragment, using the lemma [L] about its code,

    - [fstep] executes one instruction, and

    - [fdone] ends the run, if we are at the right position. *)

Ltac fapply L := eapply multi_transitive; [ eapply L; code_tac | ].

Ltac fstep :=
  eapply multi_step; [ eapply step_at; [ code_tac | reflexivity ] | ].

Ltac fdone := apply multi_refl_pc; simpl; lia.

(** The code of [a] pushes the value of [a]. *)

Lemma compile_aexp_forward : forall a C p stk st,
  code_at C p (compile_aexp a) ->
  multi (mstep C) (p, stk, st)
                  (p + length (compile_aexp a), ainterp st a :: stk, st).
Proof.
  induction a; intros C p stk st Hcode; prep;
    (* [a1 + a2], [a1 - a2], [a1 * a2]: run [a1] and [a2] first *)
    try (fapply IHa1; fapply IHa2);
    fstep; fdone.
Qed.

(** If [b] evaluates to [cond], the code of [b] continues [ofs]
    instructions after its end, and otherwise right after its end. *)

Lemma compile_bexp_forward : forall b cond ofs C p stk st,
  code_at C p (compile_bexp b cond ofs) ->
  multi (mstep C) (p, stk, st)
    (p + length (compile_bexp b cond ofs)
       + (if Bool.eqb (binterp st b) cond then ofs else 0), stk, st).
Proof.
  induction b; intros cond ofs C p stk st Hcode; prep;
    (* [a1 = a2], [a1 <= a2], [a1 < a2]: run [a1] and [a2], compare *)
    try (fapply compile_aexp_forward; fapply compile_aexp_forward; fstep;
         destruct (Bool.eqb _ _); fdone).
  - (* true *) destruct cond; prep; [ fstep | ]; fdone.
  - (* false *) destruct cond; prep; [ | fstep ]; fdone.
  - (* ~ b *)
    fapply IHb. destruct (binterp st b), cond; fdone.
  - (* b1 && b2 *)
    fapply IHb1. destruct (binterp st b1); simpl.
    + (* [b1] is true: run [b2] *)
      fapply IHb2. destruct (Bool.eqb _ _); fdone.
    + (* [b1] is false: the code of [b1] jumped *)
      destruct cond; fdone.
  - (* b1 || b2 *)
    fapply IHb1. destruct (binterp st b1); simpl.
    + (* [b1] is true: the code of [b1] jumped *)
      destruct cond; fdone.
    + (* [b1] is false: run [b2] *)
      fapply IHb2. destruct (Bool.eqb _ _); fdone.
Qed.

(** If [c] terminates in [st'], then its code runs to the end with the
    store [st']. *)

Lemma compile_com_forward : forall c st st',
  st =[ c ]=> st' ->
  forall C p stk, code_at C p (compile_com c) ->
  multi (mstep C) (p, stk, st) (p + length (compile_com c), stk, st').
Proof.
  intros c st st' Heval. induction Heval; intros C p stk Hcode.
  - (* skip *)
    prep. fdone.
  - (* x := a *)
    prep. fapply compile_aexp_forward. fstep. fdone.
  - (* c1; c2 *)
    prep. fapply IHHeval1. fapply IHHeval2. fdone.
  - (* if, [b] is true: run [c1], then jump over [c2] *)
    prep. fapply compile_bexp_forward. rewrite H. simpl.
    fapply IHHeval. fstep. fdone.
  - (* if, [b] is false: the test jumps to [c2] *)
    prep. fapply compile_bexp_forward. rewrite H. simpl.
    fapply IHHeval. fdone.
  - (* while, [b] is false: the test jumps out of the loop *)
    prep. fapply compile_bexp_forward. rewrite H. simpl. fdone.
  - (* while, [b] is true: run the body and jump back; then the rest of
       the loop runs by the induction hypothesis [IHHeval2]. *)
    apply multi_transitive with (p, stk, st'); [ | apply IHHeval2, Hcode ].
    prep. fapply compile_bexp_forward. rewrite H. simpl.
    fapply IHHeval1. fstep. fdone.
Qed.

Theorem compile_forward : forall c st st',
  st =[ c ]=> st' -> terminates (compile c) st st'.
Proof.
  intros c st st' Heval. unfold terminates, compile.
  apply (compile_com_forward c st st' Heval), code_at_whole.
Qed.


(** *** Backward Simulation *)

(** We need to count the steps of runs. [nmulti R n x y] says that [x]
    reaches [y] in [n] steps of [R]. *)

Inductive nmulti {A : Type} (R : relation A) : nat -> relation A :=
| nmulti_refl : forall x, nmulti R 0 x x
| nmulti_step : forall n x y z, R x y -> nmulti R n y z -> nmulti R (S n) x z.

Lemma multi_nmulti : forall A (R : relation A) x y,
  multi R x y -> exists n, nmulti R n x y.
Proof.
  intros A R x y H. induction H as [x | x y z Hxy Hyz [n IH]].
  - exists 0. apply nmulti_refl.
  - exists (S n). eapply nmulti_step; eassumption.
Qed.

(** Here is where we use that the machine is deterministic. A run from
    [(pc, stk, st)] that ends at a different position takes a step, and
    its first step must be the step to [cfg']. *)

Lemma nmulti_peel : forall C n pc stk st i cfg' z,
  nmulti (mstep C) n (pc, stk, st) z ->
  nth_error C pc = Some i ->
  exec i (pc, stk, st) = Some cfg' ->
  pc_of z <> pc ->
  exists n', n = S n' /\ nmulti (mstep C) n' cfg' z.
Proof.
  intros C n pc stk st i cfg' z Hrun Hi Hexec Hz.
  pose proof (step_at _ _ _ _ _ _ Hi Hexec) as Hstep. unfold mstep in Hstep.
  inversion Hrun as [cfg Heq1 Heq2 | n' cfg y z' Hy Hrest Heq1 Heq2 Heq3].
  - (* no step: [z] is the start *)
    subst. simpl in Hz. contradiction.
  - (* the first step goes to [cfg'] *)
    subst. unfold mstep in Hy. rewrite Hstep in Hy. injection Hy as <-.
    exists n'. split; [ reflexivity | assumption ].
Qed.

Lemma nmulti_pc : forall C n pc pc' stk st z,
  nmulti (mstep C) n (pc, stk, st) z -> pc = pc' ->
  nmulti (mstep C) n (pc', stk, st) z.
Proof. intros; subst; assumption. Qed.

(** The backward lemmas all have the same form: if the machine starts at
    the beginning of a fragment of compiled code, and [n] steps later the
    program counter is outside the fragment, then the machine went
    through the end of the fragment (or the target of its jump), in the
    configuration we expect; the rest of the run takes [m <= n] steps.

    This holds because the machine is deterministic, and the code of a
    fragment only jumps inside the fragment, to its end, or to the
    target. Note that the run may go on after the fragment: the body of
    a loop is followed by a jump back.

    The tactics:

    - [bapply L H]: the run [H] starts at a fragment of code described by
      the lemma [L]; replace [H] by the rest of the run,

    - [bstep H]: the same, for a single instruction, and

    - [bdone]: the run [H] starts in the expected configuration. *)

Ltac bapply L H := eapply L in H; [ | code_tac | simpl; lia ].

Ltac bstep H :=
  eapply nmulti_peel in H; [ | code_tac | reflexivity | simpl; lia ];
  destruct H as [? [? H]].

Ltac bdone :=
  match goal with
  | H : nmulti (mstep ?C) ?m _ ?z |- exists _, _ /\ nmulti (mstep ?C) _ _ ?z =>
      exists m; split; [ lia | eapply nmulti_pc; [ exact H | simpl; lia ] ]
  end.

Lemma compile_aexp_backward : forall a C p n stk st z,
  nmulti (mstep C) n (p, stk, st) z ->
  code_at C p (compile_aexp a) ->
  ~ (p <= pc_of z < p + length (compile_aexp a)) ->
  exists m, m <= n /\
    nmulti (mstep C) m (p + length (compile_aexp a), ainterp st a :: stk, st) z.
Proof.
  induction a as [k | x | a1 IHa1 a2 IHa2 | a1 IHa1 a2 IHa2 | a1 IHa1 a2 IHa2];
    intros C p n stk st z Hrun Hcode Hz; prep;
    try (bapply IHa1 Hrun; destruct Hrun as [n1 [Hn1 Hrun]];
         bapply IHa2 Hrun; destruct Hrun as [n2 [Hn2 Hrun]]);
    bstep Hrun; bdone.
Qed.

Lemma compile_bexp_backward : forall b cond ofs C p n stk st z,
  nmulti (mstep C) n (p, stk, st) z ->
  code_at C p (compile_bexp b cond ofs) ->
  ~ (p <= pc_of z < p + length (compile_bexp b cond ofs)) ->
  exists m, m <= n /\
    nmulti (mstep C) m
      (p + length (compile_bexp b cond ofs)
         + (if Bool.eqb (binterp st b) cond then ofs else 0), stk, st) z.
Proof.
  induction b; intros cond ofs C p n stk st z Hrun Hcode Hz; prep;
    (* [a1 = a2], [a1 <= a2], [a1 < a2] *)
    try (bapply compile_aexp_backward Hrun; destruct Hrun as [n1 [Hn1 Hrun]];
         bapply compile_aexp_backward Hrun; destruct Hrun as [n2 [Hn2 Hrun]];
         bstep Hrun; destruct (Bool.eqb _ _); bdone).
  - (* true *) destruct cond; prep; [ bstep Hrun | ]; bdone.
  - (* false *) destruct cond; prep; [ | bstep Hrun ]; bdone.
  - (* ~ b *)
    bapply IHb Hrun. destruct Hrun as [n1 [Hn1 Hrun]].
    destruct (binterp st b), cond; bdone.
  - (* b1 && b2 *)
    bapply IHb1 Hrun. destruct Hrun as [n1 [Hn1 Hrun]].
    destruct (binterp st b1); simpl in Hrun |- *.
    + bapply IHb2 Hrun. destruct Hrun as [n2 [Hn2 Hrun]].
      destruct (Bool.eqb _ _); bdone.
    + destruct cond; bdone.
  - (* b1 || b2 *)
    bapply IHb1 Hrun. destruct Hrun as [n1 [Hn1 Hrun]].
    destruct (binterp st b1); simpl in Hrun |- *.
    + destruct cond; bdone.
    + bapply IHb2 Hrun. destruct Hrun as [n2 [Hn2 Hrun]].
      destruct (Bool.eqb _ _); bdone.
Qed.

(** The main lemma: if the machine starts at the beginning of the code
    of [c] and later leaves it, then it went through the end of the code
    of [c], with a store [st'] such that [st =[ c ]=> st']. *)

Lemma compile_com_backward : forall c C p,
  code_at C p (compile_com c) ->
  forall n stk st z,
  nmulti (mstep C) n (p, stk, st) z ->
  ~ (p <= pc_of z < p + length (compile_com c)) ->
  exists st', st =[ c ]=> st' /\
    exists m, m <= n /\
      nmulti (mstep C) m (p + length (compile_com c), stk, st') z.
Proof.
  induction c as [ | x a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b c IH ];
    intros C p Hcode.
  - (* skip *)
    intros n stk st z Hrun Hz. exists st. split; [ apply E_Skip | bdone ].
  - (* x := a: compute [a], then store it *)
    intros n stk st z Hrun Hz. prep.
    bapply compile_aexp_backward Hrun. destruct Hrun as [n1 [Hn1 Hrun]].
    bstep Hrun.
    eexists. split; [ apply E_Asgn | bdone ].
  - (* c1; c2 *)
    intros n stk st z Hrun Hz. prep.
    bapply IH1 Hrun. destruct Hrun as [st1 [Hc1 [n1 [Hn1 Hrun]]]].
    bapply IH2 Hrun. destruct Hrun as [st2 [Hc2 [n2 [Hn2 Hrun]]]].
    exists st2. split; [ eapply E_Seq; eassumption | bdone ].
  - (* if b then c1 else c2 *)
    intros n stk st z Hrun Hz. prep.
    bapply compile_bexp_backward Hrun. destruct Hrun as [n1 [Hn1 Hrun]].
    destruct (binterp st b) eqn:Hb; simpl in Hrun.
    + (* [b] is true: run [c1], then jump over [c2] *)
      bapply IH1 Hrun. destruct Hrun as [st1 [Hc1 [n2 [Hn2 Hrun]]]].
      bstep Hrun.
      exists st1. split; [ apply E_IfTrue; assumption | bdone ].
    + (* [b] is false: the test jumps to [c2] *)
      bapply IH2 Hrun. destruct Hrun as [st2 [Hc2 [n2 [Hn2 Hrun]]]].
      exists st2. split; [ apply E_IfFalse; assumption | bdone ].
  - (* while b do c: by strong induction on the number of steps. Since
       [Hcode] comes before [n] in the statement, the induction
       hypothesis [IHn] is about the same loop at the same position. *)
    intros n. induction n as [n IHn] using lt_wf_ind.
    intros stk st z Hrun Hz. prep.
    bapply compile_bexp_backward Hrun. destruct Hrun as [n1 [Hn1 Hrun]].
    destruct (binterp st b) eqn:Hb; simpl in Hrun.
    + (* [b] is true: run the body and jump back *)
      bapply IH Hrun. destruct Hrun as [st1 [Hc [n2 [Hn2 Hrun]]]].
      bstep Hrun.
      (* The rest of the run is shorter: use the induction hypothesis. *)
      apply nmulti_pc with (pc' := p) in Hrun; [ | lia ].
      eapply IHn in Hrun as [st' [Hc' [n4 [Hn4 Hrun]]]]; [ | lia | simpl; lia ].
      exists st'. split; [ eapply E_WhileTrue; eassumption | bdone ].
    + (* [b] is false: the test jumps out of the loop *)
      exists st. split; [ apply E_WhileFalse; assumption | bdone ].
Qed.

(** At the end of the code, the machine has stopped. *)

Lemma nmulti_end : forall C n stk st z,
  nmulti (mstep C) n (length C, stk, st) z -> z = (length C, stk, st).
Proof.
  intros C n stk st z Hrun. inversion Hrun as [| n' cfg y z' Hy]; subst.
  - reflexivity.
  - unfold mstep, step in Hy. simpl in Hy.
    rewrite (proj2 (nth_error_None C (length C))) in Hy by lia.
    discriminate.
Qed.

Theorem compile_backward : forall c st st',
  terminates (compile c) st st' -> st =[ c ]=> st'.
Proof.
  unfold terminates, compile. intros c st st' Hrun.
  apply multi_nmulti in Hrun as [n Hrun].
  eapply compile_com_backward in Hrun as [st'' [Hc [m [_ Hrun]]]];
    [ | apply code_at_whole | simpl; lia ].
  (* The machine is at the end of the code with store [st'']. *)
  apply nmulti_end in Hrun. injection Hrun as <-. assumption.
Qed.


(** ** The Main Theorem *)

Theorem compile_correct : forall c st st',
  st =[ c ]=> st' <-> terminates (compile c) st st'.
Proof.
  split; [ apply compile_forward | apply compile_backward ].
Qed.

(** In the terminology of [notes_04_compcorrect], with "diverges" meaning
    "has no final state", the compiler preserves and reflects
    divergence: *)

Corollary compile_diverges : forall c st,
  (~ exists st', st =[ c ]=> st') <->
  (~ exists st', terminates (compile c) st st').
Proof.
  intros c st. split; intros Hdiv [st' H]; apply Hdiv; exists st';
    apply compile_correct; assumption.
Qed.

(** We can now reason about compiled code with the semantics of Imp. For
    example, the code of [while true do skip] is the single instruction
    [Ijmpb 1], which jumps to itself. It does not terminate: *)

Example loop_does_not_terminate : forall st st',
  ~ terminates (compile <{ while true do skip }>) st st'.
Proof.
  intros st st' H. apply compile_backward in H.
  remember <{ while true do skip }> as c eqn:Hc.
  induction H; inv Hc.
  - (* E_WhileFalse: [true] is not [false] *) discriminate.
  - (* E_WhileTrue *) apply IHceval2. reflexivity.
Qed.

(** The proof uses no axioms: *)

Print Assumptions compile_correct.


(** ** Food for Thought *)

(** - _Stuck or diverging_? [compile_diverges] says that the compiled
      code of a diverging program never reaches the end of the code. But
      a machine that does not terminate may run forever or get stuck,
      e.g. on [Iadd] with fewer than two values on the stack. Prove that
      compiled code never gets stuck. (Hint: the stack height at each
      position of compiled code is fixed. The JVM checks this property
      of bytecode, among others, before running it.)

    - _Forward simulation is not enough_. Change [compile_com] so that
      [compile_com_forward] still holds but [compile_backward] does not.
      (Hint: which programs does [compile_com_forward] say nothing
      about?) Which step of the proof of [compile_com_backward] breaks?

    - _Short-circuiting_. The code of [b1 && b2] does not evaluate [b2]
      when [b1] is false, while [binterp] always evaluates both. Why is
      the compiler still correct? Which extensions of Imp would make the
      difference observable?

    - _Optimizations_. Change [compile_aexp] to compile [APlus (ANum n1)
      (ANum n2)] to the single instruction [Ipush (n1 + n2)], and
      [compile_com] to compile [if true then c1 else c2] to the code of
      [c1]. Which proofs break, and how do you fix them?

    - _Divergence as infinite runs_. CompCert proves a forward simulation
      that also covers programs that run forever, and gets backward
      simulation from the determinism of the target, as in
      [notes_04_compcorrect]. Define a coinductive predicate for "Imp
      program [c] runs forever from [st]" and an analogous one for the
      machine, and prove that the first implies the second for the
      compiled code. Can you then derive [compile_backward]? Which
      axiom do you need? *)
