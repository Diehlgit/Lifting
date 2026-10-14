From Stdlib Require Import String List.
Import List.ListNotations.

(* A Feature is represented by a string *)
Definition feature := string.

(*A Feature Configuration is a list of features *)
Definition feat_config := list feature.

(* A Presence Condition is a Boolean expression over features *)
Inductive pc : Type :=
  | pc_Feature : feature -> pc
  | pc_And     : pc -> pc -> pc
  | pc_Or      : pc -> pc -> pc
  | pc_Not     : pc -> pc
  | pc_True    : pc
  | pc_False   : pc.

(* Function that evaluates a Presence Condition given a Feature Configuration *)
Fixpoint pc_eval (cfg : feat_config) (pc : pc) : bool :=
  match pc with
  | pc_Feature f => if in_dec String.string_dec f cfg then true else false
  | pc_And p1 p2 => pc_eval cfg p1 && pc_eval cfg p2
  | pc_Or  p1 p2 => pc_eval cfg p1 || pc_eval cfg p2
  | pc_Not p1   => negb (pc_eval cfg p1)
  | pc_True => true
  | pc_False => false
  end.

(* A Nat Variational Value is a list of pairs of a
   base type (T) with their corresponding presence conditions. *)
Definition variational_primitive_type T : Type := list (T * pc).

(* A unary operator simply maps the given function over the primtives *)

Definition app_monop {T} (op : T -> T) (v' : variational_primitive_type T) : (variational_primitive_type T) :=
  map (fun '(v, pc) => ((op v), pc)) v'.

Compute app_monop S [(1,pc_True);(0,pc_False)].

(* A binary operator like addition over variational natural values
   would need to operate over all combinations of naturals and
   presence conditions pairs. Much like vector product.
   For example:
      [(1,A);(0,~A)] + [(2,B);(3,~B)]
  ==> [(1+2,A/\B);(1+3,A/\~B);(0+2,~A/\B);(0+3,~A/\~B)]
  ==> [(3,A/\B);(4,A/\~B);(2,~A/\B);(3,~A/\~B)]*)

Fixpoint app_binop {T} (op : T -> T -> T)
  (v1' : variational_primitive_type T) (v2' : variational_primitive_type T) : (variational_primitive_type T) :=
  match v1' with
  | [] => []
  | (v1, pc1) :: rest => (map (fun '(v2, pc2) => ((op v1 v2), (pc_And pc1 pc2))) v2') ++
                         (app_binop op rest v2')
  end.

Compute app_binop Nat.add [(1,pc_True);(0,pc_False)]
                          [(2,pc_True);(3,pc_False)].

Compute app_binop Nat.add [(1,pc_True);(0,pc_False)] [].

Compute app_binop Nat.add [] [(2,pc_True);(3,pc_False)].

Lemma app_binop_distributive {T} : forall (op:T->T->T) (v1' v2':variational_primitive_type T) (v:T) (p:pc),
  app_binop op ((v, p) :: v1') v2' =
  (app_binop op [(v, p)] v2') ++ (app_binop op v1' v2').
Proof.
  intros. destruct v1'.
  - simpl. f_equal.
    rewrite app_nil_r.
    reflexivity.
  - destruct p0; simpl.
    f_equal. rewrite app_nil_r.
    reflexivity.
Qed.