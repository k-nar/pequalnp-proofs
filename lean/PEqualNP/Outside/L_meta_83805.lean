import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83805
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def symOK (T : Nat) (l : List Nat) : Bool := l.all fun i => Nat.blt i 5 && Nat.beq (swapN i T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  induction l generalizing s with
  | nil =>
    simpa [show (permN [] : Nat → Nat) = id from rfl] using h
  | cons i l ih =>
    simp only [symOK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hT
    obtain ⟨⟨hi,hs⟩,hl⟩ := hT
    have h' : Impossible u (W T) k ((s.map (swapN i)).map W).toFinset := by
      apply ih hl
      have : (s.map (swapN i)).map (permN l) = s.map (permN (i::l)) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h
    intro k' hk run
    have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
    have r2 := live_rename run (sig i) onto
    rw [←swap_ok i hi T,Nat.eq_of_beq_eq_true hs] at r2
    apply h' k' hk
    have : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
    rw [this]
    exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 10000 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 20000 then (match t.seps[i-10000]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 30000 then (match t.kws[i-20000]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-30000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 10000
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 20000
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-30000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-20000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-10000]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def dbl (x : Nat) : Nat := Nat.add x (Nat.shiftLeft x 64)
def ex (s : List Nat × List Nat) : StD := (s.1, (pairs s.1).map fun _ => s.2)
def gx (ss : List (List Nat)) (h : List Nat) : List StD := ss.map fun s => ex (s, h)
def pk : List Nat → Nat → List Nat
  | [], _ => []
  | h :: hs, m => bif Nat.beq (Nat.mod m 2) 1 then h :: pk hs (Nat.div m 2) else pk hs (Nat.div m 2)
def ey (s : List Nat × List Nat × List Nat) : StD := (s.1, s.2.2.map (pk s.2.1))
def w0 : Nat := dbl 0xaaaaaaaaaaaaaaaa
def w1 : Nat := dbl 0xcccccccccccccccc
def w2 : Nat := dbl 0xf0f0f0f0f0f0f0f0
def w3 : Nat := dbl 0xff00ff00ff00ff00
def w4 : Nat := dbl 0xffff0000ffff0000
def w5 : Nat := dbl 0xffffffff00000000
def w6 : Nat := dbl 0xaa00aa00aa00aa
def w7 : Nat := dbl 0xcc00cc00cc00cc
def w8 : Nat := dbl 0xf000f000f000f0
def w9 : Nat := dbl 0xa0a0a0a0a0a0a0a
def w10 : Nat := dbl 0xc0c0c0c0c0c0c0c
def w11 : Nat := dbl 0xf000f000f000f00
def w12 : Nat := dbl 0x2222222222222222
def w13 : Nat := dbl 0x3030303030303030
def w14 : Nat := dbl 0x3300330033003300
def w15 : Nat := dbl 0x4444444444444444
def w16 : Nat := dbl 0x5050505050505050
def w17 : Nat := dbl 0x5500550055005500
def w18 : Nat := dbl 0x8888888888888888
def w19 : Nat := dbl 0xa0a0a0a0a0a0a0a0
def w20 : Nat := dbl 0xaa00aa00aa00aa00
def w21 : Nat := dbl 0xc0c0c0c0c0c0c0c0
def w22 : Nat := dbl 0xcc00cc00cc00cc00
def w23 : Nat := dbl 0xeeeeeeeeeeeeeeee
def w24 : Nat := dbl 0xf000f000f000f000
def w25 : Nat := dbl 0xfafafafafafafafa
def w26 : Nat := dbl 0xfcfcfcfcfcfcfcfc
def w27 : Nat := dbl 0xffaaffaaffaaffaa
def w28 : Nat := dbl 0xffccffccffccffcc
def w29 : Nat := dbl 0xfff0fff0fff0fff0
def w30 : Nat := dbl 0xee00ee00ee00ee
def w31 : Nat := dbl 0xfc00fc00fc00fc
def w32 : Nat := dbl 0xe0e0e0e0e0e0e0e
def w33 : Nat := dbl 0xf0c0f0c0f0c0f0c
def w34 : Nat := dbl 0x22aa22aa22aa22aa
def w35 : Nat := dbl 0x2a2a2a2a2a2a2a2a
def w36 : Nat := dbl 0x30f030f030f030f0
def w37 : Nat := dbl 0x3f003f003f003f00
def w38 : Nat := dbl 0x5454545454545454
def w39 : Nat := dbl 0x5544554455445544
def w40 : Nat := dbl 0x7070707070707070
def w41 : Nat := dbl 0x7700770077007700
def w42 : Nat := dbl 0xa0aaa0aaa0aaa0aa
def w43 : Nat := dbl 0xa0f0a0f0a0f0a0f0
def w44 : Nat := dbl 0xa8a8a8a8a8a8a8a8
def w45 : Nat := dbl 0xaa0aaa0aaa0aaa0a
def w46 : Nat := dbl 0xaa88aa88aa88aa88
def w47 : Nat := dbl 0xaf00af00af00af00
def w48 : Nat := dbl 0xe0e0e0e0e0e0e0e0
def w49 : Nat := dbl 0xee00ee00ee00ee00
def w50 : Nat := dbl 0xf050f050f050f050
def w51 : Nat := dbl 0xf0c0f0c0f0c0f0c0
def w52 : Nat := dbl 0xf500f500f500f500
def w53 : Nat := dbl 0xfc00fc00fc00fc00
def w54 : Nat := dbl 0xff0aff0aff0aff0a
def w55 : Nat := dbl 0xff50ff50ff50ff50
def w56 : Nat := dbl 0xff88ff88ff88ff88
def w57 : Nat := dbl 0xffc0ffc0ffc0ffc0
def w58 : Nat := dbl 0xf0faf0faf0faf0fa
def w59 : Nat := dbl 0xf5f0f5f0f5f0f5f0
def w60 : Nat := dbl 0xf8f8f8f8f8f8f8f8
def w61 : Nat := dbl 0xfcf0fcf0fcf0fcf0
def w62 : Nat := dbl 0xaafaaafaaafaaafa
def w63 : Nat := dbl 0xafaaafaaafaaafaa
def w64 : Nat := dbl 0xeaeaeaeaeaeaeaea
def w65 : Nat := dbl 0xeeaaeeaaeeaaeeaa
def w66 : Nat := dbl 0xaaaa0000aaaa
def w67 : Nat := dbl 0xcccc0000cccc
def w68 : Nat := dbl 0xffffaaaaffffaaaa
def w69 : Nat := dbl 0xffffccccffffcccc
def w70 : Nat := dbl 0x222200002222
def w71 : Nat := dbl 0x444400004444
def w72 : Nat := dbl 0x888800008888
def w73 : Nat := dbl 0xf0f0fafaf0f0fafa
def w74 : Nat := dbl 0xeeee0000eeee
def w75 : Nat := dbl 0xfcfc0000fcfc
def w76 : Nat := dbl 0x202020202020202
def w77 : Nat := dbl 0x404040404040404
def w78 : Nat := dbl 0x808080808080808
def w79 : Nat := dbl 0xffff0a0affff0a0a
def w80 : Nat := dbl 0xf0f0c0c0f0f0c0c
def w81 : Nat := dbl 0x3232323232323232
def w82 : Nat := dbl 0x3333222233332222
def w83 : Nat := dbl 0x5555444455554444
def w84 : Nat := dbl 0x7777000077770000
def w85 : Nat := dbl 0xffff8888ffff8888
def w86 : Nat := dbl 0xa2a2a2a2a2a2a2a2
def w87 : Nat := dbl 0xaaaa2222aaaa2222
def w88 : Nat := dbl 0xaaaa8888aaaa8888
def w89 : Nat := dbl 0xaaaaeeeeaaaaeeee
def w90 : Nat := dbl 0xaeaeaeaeaeaeaeae
def w91 : Nat := dbl 0xc4c4c4c4c4c4c4c4
def w92 : Nat := dbl 0xc8c8c8c8c8c8c8c8
def w93 : Nat := dbl 0xcccc4444cccc4444
def w94 : Nat := dbl 0xcccc8888cccc8888
def w95 : Nat := dbl 0xcccceeeecccceeee
def w96 : Nat := dbl 0xcececececececece
def w97 : Nat := dbl 0xeeee0000eeee0000
def w98 : Nat := dbl 0xf2f2f2f2f2f2f2f2
def w99 : Nat := dbl 0xf4f4f4f4f4f4f4f4
def w100 : Nat := dbl 0xfefefefefefefefe
def w101 : Nat := dbl 0xffff2222ffff2222
def w102 : Nat := dbl 0xffff4444ffff4444
def w103 : Nat := dbl 0xffffeeeeffffeeee
def w104 : Nat := dbl 0xee000000ee
def w105 : Nat := dbl 0xaeae0000aeae
def w106 : Nat := dbl 0xf4f40000f4f4
def w107 : Nat := dbl 0xfefe0000fefe
def w108 : Nat := dbl 0xe000e000e000e
def w109 : Nat := dbl 0x70007000700070
def w110 : Nat := dbl 0x77000000770000
def w111 : Nat := dbl 0xaa00ee00aa00ee
def w112 : Nat := dbl 0xae00ae00ae00ae
def w113 : Nat := dbl 0xe000e000e000e0
def w114 : Nat := dbl 0xee000000ee0000
def w115 : Nat := dbl 0xfe00fe00fe00fe
def w116 : Nat := dbl 0xff00ee00ff00ee
def w117 : Nat := dbl 0xa0a0e0e0a0a0e0e
def w118 : Nat := dbl 0xf0f04040f0f0404
def w119 : Nat := dbl 0xf0f0e0e0f0f0e0e
def w120 : Nat := dbl 0x6666666666666666
def w121 : Nat := dbl 0xffff0202ffff0202
def w122 : Nat := dbl 0xffff0808ffff0808
def w123 : Nat := dbl 0xffffc8c8ffffc8c8
def w124 : Nat := dbl 0xff00ff88ff00ff88
def w125 : Nat := dbl 0xff08ff08ff08ff08
def w126 : Nat := dbl 0xffffff88ffffff88
def w127 : Nat := dbl 0xffc8ffc8ffc8ffc8
def w128 : Nat := dbl 0xffccff88ffccff88
def w129 : Nat := dbl 0xf0f0f2f2f0f0f2f2
def w130 : Nat := dbl 0xf0f0f8f8f0f0f8f8
def w131 : Nat := dbl 0xfcfcf8f8fcfcf8f8
def w132 : Nat := dbl 0xfff8fff8fff8fff8
def w133 : Nat := dbl 0xaaaa0000aaaa0000
def w134 : Nat := dbl 0xcccc0000cccc0000
def w135 : Nat := dbl 0xf0f00000f0f00000
def w136 : Nat := dbl 0xffa0ffa0ffa0ffa0
def w137 : Nat := dbl 0xffccff00ffccff00
def w138 : Nat := dbl 0xfff0ff00fff0ff00
def w139 : Nat := dbl 0xffffff00ffffff00
def w140 : Nat := dbl 0xffffffffffff0000
def w141 : Nat := dbl 0xffffffff88888888
def w142 : Nat := dbl 0xaaaaaa00aaaaaa00
def w143 : Nat := dbl 0xaaaaaaaaaaaa0000
def w144 : Nat := dbl 0xcc88cc88cc88cc88
def w145 : Nat := dbl 0xcccccc00cccccc00
def w146 : Nat := dbl 0xcccccccccccc0000
def w147 : Nat := dbl 0xf0f0c0c0f0f0c0c0
def w148 : Nat := dbl 0xffeeffeeffeeffee
def w149 : Nat := dbl 0xeeeeeeeeeeee0000
def w150 : Nat := dbl 0xf0e0f0e0f0e0f0e0
def w151 : Nat := dbl 0xffccffccffcc0000
def w152 : Nat := dbl 0xffccffccffccff00
def s26_T : Nat := dbl 0xe8e8e8e8e8e8e8e8
def s26_R : List Nat := [0, 1, 2]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  intro s h
  cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[(3,1),(6,4),(3,2),(5,4),(5,1),(6,2)],[],[[]])
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGood s26_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def s26_D3 : List StD := [
ey ([w0,w1,w2],[10000,10001,10002,10003,10004,10005],[15,60,51])]
def s26_D2 : List StD := []
theorem s26_I2 : LevelN true s26_T 2 s26_D2 := by intro s h; cases h
noncomputable def s26_q3 (i : Nat) : Bool := levelOK true s26_T s26_t 2 (s26_D2.map Prod.fst) ((s26_D3.drop (i*16)).take 16)
theorem s26_C3x0 : s26_q3 0 = true := by decide +kernel
theorem s26_I3 : LevelN true s26_T 3 s26_D3 := levelStep s26_B s26_W s26_I2 (chunks 16 s26_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s26_C3x0
  ))
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_I3 (by decide +kernel)
def s24_T : Nat := dbl 0xece8ece8ece8ece8
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (dbl 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s24_B s26_B s26_L (by decide +kernel)
def s24_Z : List SliceD := [(dbl 0xff00ff00ff00ff,4,[0, 1, 2])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_S0,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[[]])
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGood s24_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def s24_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def s24_D3 : List StD := []
theorem s24_I3 : LevelN true s24_T 3 s24_D3 := by intro s h; cases h
noncomputable def s24_q4 (i : Nat) : Bool := levelOK true s24_T s24_t 3 (s24_D3.map Prod.fst) ((s24_D4.drop (i*16)).take 16)
theorem s24_C4x0 : s24_q4 0 = true := by decide +kernel
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep s24_B s24_W s24_I3 (chunks 16 s24_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s24_C4x0
  ))
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_I4 (by decide +kernel)
def s28_T : Nat := dbl 0xecc8ecc8ecc8ecc8
def s28_R : List Nat := [0, 1, 2, 3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  intro s h
  cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[(3,1),(14,12),(3,2),(13,12),(6,2),(13,9),(10,2),(13,5),(11,2),(10,0),(6,4),(13,1),(7,2),(6,0),(10,8),(3,0),(6,5),(7,5),(11,9),(3,5),(3,9),(14,4)],[],[[]])
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGood s28_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def s28_D5 : List StD := [
ey ([w0,w1,w2,w3],[10000,10001,10002,10003,10004,10005,30000,10006,10007],[79,124,460,115,451,496])]
set_option maxHeartbeats 0 in
noncomputable def s28_D4 : List StD := [
ey ([w6,w0,w1,w2,w3],[10000,10001,10004,10005,10002,10003,10006,10007,10008,30000],[16,3,516,128,3,12,352,3,3,12]),
ey ([w7,w0,w1,w2,w3],[10002,10003,10004,10005,10000,10001,10006,10007,10009],[3,16,12,64,3,3,3,12,416,12]),
ey ([w8,w0,w1,w2,w3],[10000,10002,10003,10001,10010,10004,10005,10006,10007,10011,30000],[1026,17,32,256,9,6,6,9,9,704]),
ey ([w9,w0,w1,w2,w3],[10000,10001,10006,10007,10002,10003,10004,10005,10012,30000],[16,3,128,516,3,352,12,3,3,12]),
ey ([w10,w0,w1,w2,w3],[10002,10003,10006,10007,10000,10004,10005,10010,10013],[3,16,32,12,3,3,3,448,12,12]),
ey ([w11,w0,w1,w2,w3],[10000,10002,10003,10001,10014,10004,10005,10006,10007,10011,30000],[1026,17,64,128,9,6,6,9,9,800]),
ey ([w12,w0,w1,w2,w3],[10004,10005,10006,10007,10000,10002,10003,10010,10015],[64,16,3,12,416,3,12,3,12,3]),
ey ([w13,w0,w1,w2,w3],[10002,10003,10006,10007,10000,10004,10005,10010,10013],[3,128,64,12,3,3,3,304,12,12]),
ey ([w14,w0,w1,w2,w3],[10002,10003,10004,10005,10000,10006,10007,10009,10014],[3,256,12,64,3,3,3,12,176,12]),
ey ([w15,w0,w1,w2,w3],[10004,10005,10006,10007,10000,10002,10003,10010,10015],[32,128,3,12,336,3,12,3,12,3]),
ey ([w16,w0,w1,w2,w3],[10000,10001,10006,10007,10002,10003,10004,10005,10012,30000],[32,3,64,516,3,400,12,3,3,12]),
ey ([w17,w0,w1,w2,w3],[10000,10001,10004,10005,10002,10003,10006,10007,10008,30000],[32,3,516,64,3,12,400,3,3,12]),
ey ([w18,w0,w1,w2,w3],[10004,10006,10007,10005,30000,10000,10002,10003,10010,10016],[64,32,17,18,896,9,6,9,6,9]),
ey ([w19,w0,w1,w2,w3],[10000,10006,10007,10010,10017,10002,10003,10004,10005,30000],[64,17,256,6,9,672,6,9,7,6]),
ey ([w20,w0,w1,w2,w3],[10000,10004,10005,10014,10018,10002,10003,10006,10007,30000],[64,17,6,256,9,6,672,7,9,6]),
ey ([w0,w21,w1,w2,w3],[10002,10006,10007,10003,30000,10000,10004,10005,10010,10019],[17,9,9,9,256,64,18,672,6,6]),
ey ([w0,w22,w1,w2,w3],[10002,10004,10005,10003,30000,10000,10006,10007,10014,10020],[17,9,9,9,256,18,64,6,672,6]),
ey ([w0,w1,w23,w2,w3],[10004,10006,10007,10005,30000,10000,10002,10003,10010,10016],[608,128,9,6,256,9,6,17,18,9]),
ey ([w0,w1,w24,w2,w3],[10000,10001,10002,10003,10004,10005,10006,10007,30000],[3,12,12,12,3,3,3,32,128,336]),
ey ([w0,w1,w2,w25,w3],[10000,10006,10007,10010,10014,10002,10003,10004,10005,30000],[9,832,32,6,9,17,17,128,6,6]),
ey ([w0,w1,w2,w26,w3],[10002,10006,10007,10003,30000,10000,10004,10005,10010,10019],[9,9,17,9,832,32,6,128,6,18]),
ey ([w0,w1,w2,w3,w27],[10000,10004,10005,10010,10014,10002,10003,10006,10007,30000],[9,6,832,32,9,17,9,6,6,128]),
ey ([w0,w1,w2,w3,w28],[10002,10004,10005,10003,30000,10000,10006,10007,10014,10020],[9,9,9,17,6,832,32,6,18,128]),
ey ([w0,w1,w2,w3,w29],[10000,10001,10002,10003,10004,10005,10006,10007,30000],[3,12,12,12,3,3,3,416,16,64])]
set_option maxHeartbeats 0 in
noncomputable def s28_D3 : List StD := [
ey ([w30,w0,w1,w2],[10000,10001,10002,10003,10004,10005],[12,3,48,3,12,3]),
ey ([w31,w0,w1,w2],[10002,10003,10004,10011,10000,10021],[3,48,12,3,3,12]),
ey ([w32,w0,w1,w3],[10000,10001,10002,10003,10004,10005],[12,3,48,3,12,3]),
ey ([w33,w0,w1,w3],[10002,10003,10013,10014,10004,10005],[3,12,48,3,3,12]),
ey ([w34,w1,w2,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w35,w1,w2,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w36,w0,w1,w3],[10000,10002,10003,10004,10005,10014],[6,25,24,33,6,33]),
ey ([w37,w0,w1,w2],[10000,10002,10003,10004,10005,10014],[6,33,24,33,6,25]),
ey ([w38,w1,w2,w3],[10001,10015,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w39,w1,w2,w3],[10001,10015,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w40,w0,w1,w3],[10000,10001,10002,10003,10004,10005],[12,3,48,3,12,3]),
ey ([w41,w0,w1,w2],[10000,10001,10002,10003,10004,10005],[12,3,48,3,12,3]),
ey ([w19,w1,w25,w3],[10000,10006,10007,10014,10017,10012],[17,32,6,9,9,6]),
ey ([w42,w1,w2,w3],[10000,10001,10002,10003,10004,10006,10007],[3,12,12,3,3,112]),
ey ([w43,w0,w1,w3],[10000,10002,10004,10005,10014,10006,10007],[14,13,12,17,98,17]),
ey ([w44,w1,w2,w3],[10002,10003,10004,10010,10014,10006,10007],[3,3,3,28,24,100]),
ey ([w20,w1,w2,w27],[10000,10004,10005,10010,10018,10008],[17,6,32,9,9,6]),
ey ([w45,w1,w2,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w46,w1,w2,w3],[10002,10003,10004,10005,10009,10020],[3,3,3,12,48,12]),
ey ([w0,w47,w1,w2],[10000,10002,10004,10005,10014,10006,10007],[98,17,14,17,12,13]),
ey ([w0,w1,w48,w3],[10000,10002,10004,10005,10014,10006,10007],[17,14,98,13,17,12]),
ey ([w0,w1,w49,w2],[10000,10002,10004,10005,10006,10007,10010],[65,50,14,49,65,12]),
ey ([w0,w1,w24,w29],[10000,10001,10002,10003,10011],[3,12,12,3,3,16]),
ey ([w0,w1,w50,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w0,w1,w51,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w0,w1,w2,w52],[10000,10001,10002,10003,10004,10006,10007],[3,12,12,3,3,112]),
ey ([w0,w1,w2,w53],[10000,10001,10002,10003,10004,10006,10007],[3,12,12,3,3,112]),
ey ([w0,w1,w2,w54],[10000,10010,10004,10011,10002,10006,10007],[3,12,112,3,3,12]),
ey ([w0,w1,w2,w55],[10000,10010,10002,10003,10004,10006,10007],[3,12,12,3,3,112]),
ey ([w0,w1,w2,w56],[10010,10020,10004,10005,10002,10006,10007],[3,12,112,3,3,12]),
ey ([w0,w1,w2,w57],[10000,10001,10002,10003,10004,10006,10007],[3,12,12,3,3,112]),
ey ([w0,w1,w58,w3],[10000,10014,10004,10005,10006,10011],[3,12,48,3,3,12]),
ey ([w0,w1,w59,w3],[10000,10014,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w0,w1,w60,w3],[10014,10019,10004,10005,10006,10007],[3,12,48,3,3,12]),
ey ([w0,w1,w61,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w62,w1,w2,w3],[10000,10001,10002,10003,10006,10007],[3,12,12,3,3,48]),
ey ([w63,w1,w2,w3],[10000,10001,10002,10003,10004,10005],[3,12,12,3,3,48]),
ey ([w1,w64,w2,w3],[10000,10002,10003,10006,10007,10016],[7,33,25,6,6,24]),
ey ([w1,w65,w2,w3],[10000,10002,10003,10004,10005,10018],[7,25,33,6,6,24])]
def s28_D2 : List StD := []
theorem s28_I2 : LevelN true s28_T 2 s28_D2 := by intro s h; cases h
noncomputable def s28_q3 (i : Nat) : Bool := levelOK true s28_T s28_t 2 (s28_D2.map Prod.fst) ((s28_D3.drop (i*16)).take 16)
theorem s28_C3x0 : s28_q3 0 = true := by decide +kernel
theorem s28_C3x1 : s28_q3 1 = true := by decide +kernel
theorem s28_C3x2 : s28_q3 2 = true := by decide +kernel
theorem s28_I3 : LevelN true s28_T 3 s28_D3 := levelStep s28_B s28_W s28_I2 (chunks 16 s28_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s28_C3x0
  · exact s28_C3x1
  · exact s28_C3x2
  ))
noncomputable def s28_q4 (i : Nat) : Bool := levelOK true s28_T s28_t 3 (s28_D3.map Prod.fst) ((s28_D4.drop (i*16)).take 16)
theorem s28_C4x0 : s28_q4 0 = true := by decide +kernel
theorem s28_C4x1 : s28_q4 1 = true := by decide +kernel
theorem s28_I4 : LevelN true s28_T 4 s28_D4 := levelStep s28_B s28_W s28_I3 (chunks 16 s28_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s28_C4x0
  · exact s28_C4x1
  ))
noncomputable def s28_q5 (i : Nat) : Bool := levelOK true s28_T s28_t 4 (s28_D4.map Prod.fst) ((s28_D5.drop (i*16)).take 16)
theorem s28_C5x0 : s28_q5 0 = true := by decide +kernel
theorem s28_I5 : LevelN true s28_T 5 s28_D5 := levelStep s28_B s28_W s28_I4 (chunks 16 s28_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s28_C5x0
  ))
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_I5 (by decide +kernel)
def s29_T : Nat := dbl 0xeec8eec8eec8eec8
def s29_R : List Nat := [0, 1, 2, 3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (dbl 0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s29_B s26_B s26_L (by decide +kernel)
def s29_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f,4,[0, 1, 3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_S0,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[[]])
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGood s29_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def s29_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def s29_D3 : List StD := []
theorem s29_I3 : LevelN true s29_T 3 s29_D3 := by intro s h; cases h
noncomputable def s29_q4 (i : Nat) : Bool := levelOK true s29_T s29_t 3 (s29_D3.map Prod.fst) ((s29_D4.drop (i*16)).take 16)
theorem s29_C4x0 : s29_q4 0 = true := by decide +kernel
theorem s29_I4 : LevelN true s29_T 4 s29_D4 := levelStep s29_B s29_W s29_I3 (chunks 16 s29_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s29_C4x0
  ))
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_I4 (by decide +kernel)
def s23_T : Nat := dbl 0xeeeceec8eeeceec8
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (dbl 0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s23_B s24_B s24_L (by decide +kernel)
theorem s23_S1 : SliceN true s23_R s23_T (dbl 0xff00ff00ff00ff,6,[0, 1, 2, 4]) := mkSlice (w:=0) s23_B s28_B s28_L (by decide +kernel)
theorem s23_S2 : SliceN true s23_R s23_T (dbl 0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s23_B s29_B s29_L (by decide +kernel)
theorem s23_S3 : SliceN true s23_R s23_T (dbl 0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) s23_B s26_B s26_L (by decide +kernel)
def s23_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]),(dbl 0xff00ff00ff00ff,6,[0, 1, 2, 4]),(dbl 0xffff0000ffff,5,[0, 1, 2, 3]),(dbl 0xf0f00000f0f,4,[0, 1, 3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_S0,s23_S1,s23_S2,s23_S3,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,3)]),(1,[(2,1,3)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(1,0,3)]),(1,[(1,1,3)]),(1,[(0,0,1),(1,3,4)]),(1,[(1,0,1),(3,3,4)]),(1,[(1,1,2),(3,3,4)]),(1,[(0,0,1),(1,2,4)]),(1,[(1,0,1),(3,2,4)]),(1,[(1,1,3),(3,2,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,1),(2,3,4)]),(1,[(1,0,1),(0,2,4)]),(1,[(1,0,1),(0,3,4)]),(1,[(2,0,2),(1,3,4)]),(1,[(2,0,3),(1,2,4)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[(29,28),(30,28),(21,5),(21,17),(6,2),(18,2),(13,5),(3,1),(10,2),(3,2),(25,17),(19,17),(7,5),(10,8),(3,0),(9,8),(6,5),(19,1),(19,2),(26,24),(9,12),(21,20),(25,24),(3,5),(7,1),(7,2),(14,12),(13,12),(3,17),(22,20),(9,24),(10,12),(18,17),(6,20),(31,28),(6,4)],[],[[]])
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGood s23_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def s23_D7 : List StD := [
ey ([w0,w1,w2,w3,w4],[10000,10001,10002,10003,1,10004,10005,10006,30000,10007,10008,0,2,10009,10010,3],[8963,10537,9361,12613,2858,1682,4934,1176,32876,16532])]
set_option maxHeartbeats 0 in
noncomputable def s23_D6 : List StD := [
ey ([w66,w0,w1,w2,w3,w4],[10001,3,10007,10004,10006,10003,10008,4,30000,10000,10002,10005,10010,1],[2,261,266,208,1282,773,554,720,2818,45,85,2311,216,2090,6288]),
ey ([w67,w0,w1,w2,w3,w4],[10000,3,10009,10003,10004,10006,10008,5,10001,30000,10011,10002,10005,10010,1],[517,2,26,224,4610,1285,29,101,2567,1304,1376,2818,232,2074,10400]),
ey ([w9,w0,w1,w2,w3,w4],[10001,3,10007,10005,10006,10002,6,10000,30000,10010,10008,10003,10004,1],[2,261,2306,592,266,389,4482,1232,170,4359,1045,45,4688,4138,600]),
ey ([w10,w0,w1,w2,w3,w4],[10000,3,10009,10002,10005,10006,10008,7,10001,30000,10012,10003,10004,10010,1],[517,2,4610,224,26,1285,2567,101,29,2818,1376,1304,2272,2074,8360]),
ey ([w12,w0,w1,w2,w3,w4],[10003,10004,10002,10005,10008,10006,10,10001,10009,30000,10013,10010,3,10014,1,8,9],[33280,66048,4611,112,4620,9088,771,368,780,1155,240,1164,113,15,2132]),
ey ([w15,w0,w1,w2,w3,w4],[10003,10004,10002,10005,10008,10006,11,10000,10007,10015,30000,10010,10011,10012,3,8,10014,9],[132096,33792,17411,112,17420,66944,643,240,652,8451,368,4364,113,15,2132]),
ey ([w18,w0,w1,w2,w3,w4],[10004,10005,10002,10003,10008,10013,10015,8,30000,10000,10001,10006,10010,3,10016,10,11],[33024,65792,8449,400,8450,16736,585,2256,582,1065,2224,1062,2193,15,4242]),
ey ([w0,w1,w23,w2,w3,w4],[10004,10005,10002,10003,10008,30000,9,10006,10007,10009,10010,10011,10012,3,10016,10,11],[17184,65568,553,720,550,32800,4361,464,2310,8225,112,8226,209,15,1106]),
ey ([w0,w1,w2,w25,w3,w4],[10001,3,10000,10002,10005,10006,12,10008,10013,10007,30000,10003,10004,10010,1],[1541,3078,2,228,30,3331,1281,673,281,5122,2272,2074,224,26,8296]),
ey ([w0,w1,w2,w26,w3,w4],[10000,3,10001,10005,10006,13,10002,10015,10009,10010,30000,10008,10012,10003,10004,1],[4357,17539,1153,2321,201,17414,2,6164,4172,9218,16944,16458,560,1034,568]),
ey ([w0,w1,w2,w3,w4,w68],[10001,3,10000,10003,10004,10006,14,10008,10013,10007,30000,10002,10005,10010,1],[1541,30,228,3078,2,281,673,3331,1281,232,2074,26,10336,224,5122]),
ey ([w0,w1,w2,w3,w4,w69],[10000,3,10001,10004,10006,15,10003,10008,10015,10009,30000,10011,10002,10005,10010,1],[2565,329,657,9475,1281,2124,2196,9222,2,184,8266,1034,24624,176,5122])]
set_option maxHeartbeats 0 in
noncomputable def s23_D5 : List StD := [
ey ([w70,w0,w1,w2,w3,w4],[10008,10004,10006,10005,10003,10000,10009,10002,10007,10010,10011,10013,10015,0,30000],[4096,256,24578,5,128,96,18,5,104,18,5,3080,5,18,513]),
ey ([w71,w0,w1,w2,w3,w4],[10004,10008,10003,10010,10001,10007,10000,10015,10005,10006,10009,10013],[1024,2048,5,10,256,48,5,10,192,5,10,48,515,5,10]),
ey ([w72,w0,w1,w2,w3,w4],[10004,10008,10015,10013,10005,10002,10006,10003,10007,10009,10010,10016,30000,0,1,16],[512,256,12289,20482,32768,2060,129,66,52,129,66,56,67,129,1026]),
ey ([w66,w67,w0,w1,w2,w3],[10006,10008,10000,10002,10001,3,10005,10003,10004,10011,10017,10018,17],[4168,32,1048,168,3,2116,32,448,3,532,388,3,528,3,3]),
ey ([w66,w12,w1,w2,w3,w4],[10004,10008,10006,10003,10005,10009,10000,10013,10001,10002,10007,10010,10014,2,30000],[8288,4256,16417,6,512,1024,9,6,8272,9,6,400,7,9,2050]),
ey ([w66,w0,w1,w2,w3,w68],[10012,10006,10008,10013,10004,3,10003,10002],[32,9,176,6,32,9,80,6,32,9,9,9,6,80,6]),
ey ([w66,w0,w1,w73,w3,w4],[10007,10019,10008,10006,10003,10004,10005,10000,10002,10010,10018,10020,0],[2048,3,4096,12,256,3,48,12,1216,3,3,3,12,48,516]),
ey ([w66,w1,w23,w2,w3,w4],[10004,10008,10007,10005,10006,10000,10011,10003,10002,10009,10010,10013,10015,10021,10022,2,30000],[68,4096,66049,18,256,2048,129,18,68,16417,8226,32808,19,129,1026]),
ey ([w67,w0,w1,w2,w3,w69],[10006,10021,10008,10009,10004,3,10003,10015,10002],[10,32,80,5,32,10,10,5,130,80,5,32,5,304,5]),
ey ([w74,w0,w1,w23,w2,w3],[10004,10003,10008,10002,10005,10006,17,10007,10009,10010,10016,10019,10021,30000,2],[24,24,16384,3,516,1408,4096,3,36,2048,3,36,8193,8260,37]),
ey ([w74,w0,w1,w2,w3],[10022,10019,10003,10004,10002,10005,10008,17,10012,10006,10009,10010,10021],[1073,306,60,2256,1283,4109,1601,270,834,708]),
ey ([w74,w0,w1,w2,w3,w4],[10001,10007,10000,10009,10004,10008,10003,10010,10005,10006],[12,3,80,160,256,3,12,12,12,3,3,3,560,80,160]),
ey ([w75,w0,w1,w2,w26,w3],[10009,10008,10015,10010,10004,10012,10002,10005,10003,10006,10017,10021,10023,2],[5,224,208,8192,10,5,2049,5,5,4144,1024,10,256,514,10]),
ey ([w75,w0,w1,w2,w3],[10000,10009,3,10006,10003,18,10004,10008,10002,10005,10010,10012,10019],[771,6912,848,1320,6147,83,139,6224,6280,184]),
ey ([w30,w0,w1,w23,w2,w4],[10004,10005,10008,10002,10006,10003,30000,10007,10009,10010,10013,10015,10016,1],[20,20,8192,21,518,4480,2048,33,10,1024,33,10,65,66,33]),
ey ([w30,w0,w1,w2,w4],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10003,10010,30000],[300,291,2352,3168,15,540,204,531,195,720]),
ey ([w76,w0,w1,w2,w3,w4],[10008,10005,10010,10004,10002,10009,10021,10003,10006,10007,10012,10015,10023,2,30000],[2048,512,128,5,24578,96,104,5,18,5128,5,18,257,18,5]),
ey ([w77,w0,w1,w2,w3,w4],[10008,10005,10002,10006,10001,10007,10015,10021,10004,10009,10010,10013],[512,2048,256,9,6,48,192,9,6,48,9,6,9,6,1025]),
ey ([w78,w0,w1,w2,w3,w4],[10008,10005,10004,10012,10019,10015,10021,10002,10006,10007,10009,10010,30000,1,2,19],[1024,512,32768,12289,20482,24,100,257,130,28,257,130,257,130,2049]),
ey ([w9,w10,w0,w1,w3,w4],[10010,10008,10003,10021,10001,3,10004,10002,10005,10016,10024,10025,20],[4164,32,1044,3,164,2120,32,3,448,536,3,392,3,400,3]),
ey ([w9,w12,w1,w2,w3,w4],[10008,10005,10010,10002,10004,10009,10013,10021,10001,10003,10006,10007,10014,0,30000],[8352,4192,512,5,16418,2048,8336,5,10,336,5,10,1025,10,5]),
ey ([w9,w0,w1,w2,w3,w79],[10007,10026,10008,10010,10004,10002,10005,10003,10006,10021,10022,10025,2],[1024,3,128,12,4096,3,2576,12,96,3,3,3,260,112,12]),
ey ([w9,w0,w1,w25,w3,w4],[10011,10010,10008,10013,10005,3,10002,10003],[32,9,32,6,176,9,32,6,80,9,9,9,6,80,6]),
ey ([w9,w1,w23,w2,w3,w4],[10008,10005,10007,10004,10010,10016,10021,10002,10027,10003,10006,10009,10013,10015,0,30000],[36,8192,512,17,34818,4096,36,17,130,16456,321,322,1025,130,17]),
ey ([w10,w0,w1,w26,w3,w4],[10021,10010,10008,10009,10005,3,10002,10015,10003],[9,32,32,6,80,9,129,129,9,32,6,80,6,304,6]),
ey ([w32,w0,w1,w23,w3,w4],[10005,10002,10008,10003,10004,10006,20,10007,10009,10010,10016,10026,10027,30000,0],[24,24,16384,36,3,1408,4096,36,3,2048,36,3,8260,8193,517]),
ey ([w32,w0,w1,w2,w3,w4],[10001,10007,10000,10009,10008,10005,10002,10006,10004,10010],[12,3,256,144,96,3,12,12,12,3,3,3,144,96,528]),
ey ([w32,w0,w1,w3,w4],[10027,10026,10003,10004,10002,10005,10008,20,10011,10006,10009,10010,10021],[1037,270,708,60,1283,1601,4145,834,306,2256]),
ey ([w80,w0,w1,w3,w4],[10022,3,10010,10002,21,10009,10015,10005,10008,10003,10004,10006,10024,10026],[1601,5634,2580,1672,12321,293,169,12548,4234,284]),
ey ([w80,w0,w1,w3,w4,w69],[10009,10008,10015,10006,10005,10003,10004,10002,10010,10011,10021,10024,10028,0],[5,96,10,112,8192,5,5,1025,5,10,4624,2048,258,10,128]),
ey ([w12,w15,w0,w2,w3,w4],[10004,10008,10005,10002,10006,10003,10009,10010,10015,30000],[512,256,33,18,12,64,33,18,12,33,18,12,19,33,130]),
ey ([w12,w15,w1,w2,w3,w4],[10004,10008,10005,10002,10006,10003,10007,10010,10013,30000],[512,64,33,18,12,256,33,18,12,33,18,12,19,33,130]),
ey ([w12,w18,w1,w2,w3,w4],[10004,10008,10005,10002,10006,10003,10009,10010,10014,10016,30000,0],[2048,512,33,18,12,256,1089,1090,1092,33,18,12,19,33,130]),
ey ([w12,w0,w23,w2,w3,w4],[10004,10008,10005,10002,10006,10003,10013,10029,10010,10014,10016,0],[1024,2048,33,18,12,512,33,18,12,193,194,196,19,33,258]),
ey ([w12,w1,w2,w25,w3,w4],[10008,10005,10002,10006,10013,10026,10020,10003,10004,10007,10010,10015,10027],[512,4288,2048,9,6,48,48,9,6,256,9,6,9,6,1025]),
ey ([w12,w1,w2,w3,w4,w68],[10004,10008,10003,10010,10013,10029,10002,10005,10006,10007,10015,10021,10030],[512,5,10,6208,1024,5,10,48,48,259,5,5,10,10,128]),
ey ([w81,w0,w1,w2,w3,w4],[10000,10009,10004,10008,10005,10002,10006,10003,10007,10010],[3,256,132,72,48,3,3,3,3,132,72,48,76,132,520]),
ey ([w82,w0,w1,w2,w3,w4],[10000,10009,10004,10008,10005,10002,10006,10003,10007,10010],[3,256,132,72,48,3,3,3,3,132,72,48,76,132,520]),
ey ([w15,w18,w0,w2,w3,w4],[10004,10008,10005,10002,10006,10003,10007,10010,10014,10016,10023,10028,30000,0],[8192,512,33,18,12,256,1089,4162,2116,33,18,12,19,33,130]),
ey ([w15,w1,w23,w2,w3,w4],[10004,10008,10005,10002,10006,10003,10015,10021,10010,10014,10016,0],[1024,2048,33,18,12,512,33,18,12,193,194,196,19,33,258]),
ey ([w38,w0,w1,w2,w3,w4],[10001,10007,10004,10008,10005,10002,10006,10003,10009,10010],[256,3,132,72,48,3,132,72,48,3,3,3,76,132,520]),
ey ([w83,w0,w1,w2,w3,w4],[10001,10007,10004,10008,10005,10002,10006,10003,10009,10010],[256,3,132,72,48,3,132,72,48,3,3,3,76,132,520]),
ey ([w40,w18,w0,w1,w3,w4],[10013,10015,10005,10002,10008,10003,10004,22,10006,10007,10009,10010,10016,30000,19,3],[16384,98,97,272,12,1024,512,8336,40964,4099,274,14,273,13,2068]),
ey ([w84,w18,w0,w1,w2,w3],[10004,10013,10015,10003,10008,10002,10005,23,10006,10007,10009,10010,10016,30000,16,3],[16384,100,98,9,2064,1024,512,40961,8336,4102,9,276,9,274,273]),
ey ([w18,w0,w1,w2,w3,w85],[10004,10013,10015,10003,10008,10002,10005,16,30000,10006,10010,10016,10028,2],[256,4096,257,400,8192,2054,9,532,100,9,530,98,529,9,1040]),
ey ([w18,w0,w1,w2,w56,w4],[10004,10005,10008,10002,10006,10003,30000,10010,10013,10015,10016,1],[64,64,65,2048,66,1792,33,20,10,33,20,10,21,33,134]),
ey ([w18,w0,w1,w60,w3,w4],[10005,10013,10015,10002,10008,10003,10004,19,30000,10006,10010,10016,10023,0],[256,4096,8192,400,257,2054,100,532,9,98,530,9,528,9,1041]),
ey ([w18,w0,w23,w2,w3,w4],[10004,10008,10005,10007,10013,10016,10029,10002,10006,10003,10009,10010,10015,10023,10028,30000],[1024,32768,8201,32778,16396,4096,513,258,132,81,82,84,259,513,2050]),
ey ([w18,w1,w23,w2,w3,w4],[10004,10008,10005,10009,10015,10016,10021,10002,10006,30000,10003,10007,10010,10013],[2048,512,521,522,524,8192,1025,258,132,81,82,84,259,1025,4098]),
ey ([w86,w0,w1,w2,w3,w4],[10004,10012,10019,10008,10005,10002,10006,10003,10010,10015],[512,6,129,72,48,6,129,72,48,129,6,6,73,129,264]),
ey ([w44,w0,w1,w2,w3,w4],[10004,10012,10005,10019,10002,10008,10006,10003,10009,10010,10015,10020,19],[256,10,4225,96,20,10,3073,96,20,11,10,10,97,21,548]),
ey ([w87,w0,w1,w2,w3,w4],[10004,10008,10013,10005,10002,10006,10003,10011,10010,10015],[512,132,65,34,24,132,65,34,24,65,34,132,35,65,258]),
ey ([w88,w0,w1,w2,w3,w4],[10004,10005,10011,10026,10003,10008,10010,10002,10006,10009,10015,10030,16],[512,12,17,96,4226,12,17,96,3074,17,12,14,289,17,98]),
ey ([w0,w89,w1,w2,w3,w4],[10002,10029,10004,10008,10007,10006,10003,10005,10009,10010,10015,10018,17,30000,0],[1024,18,68,40,2305,18,24580,12296,4225,18,42,19,44,69,521]),
ey ([w0,w90,w1,w2,w3,w4],[10026,10011,10003,10008,10005,10009,10002,10006,10004,10010,10015,10025,20,30000,2],[1024,3,2084,136,80,3,4356,12296,24592,3,3,3,140,84,520]),
ey ([w0,w91,w1,w2,w3,w4],[10008,10005,10002,10006,10003,10004,10015,10007,10009,10010,10012,10014,0],[4416,2240,48,9,6,1024,48,9,6,48,9,6,9,6,513]),
ey ([w0,w92,w1,w2,w3,w4],[10008,10005,10003,10015,10013,10002,10006,3,10007,10009,10010,10027,10031,10032,19,30000],[648,8216,2060,65,34,256,16516,49153,32898,4116,65,34,65,34,1025]),
ey ([w0,w93,w1,w2,w3,w4],[10004,10008,10003,10010,10015,10002,10005,10006,10007,10009,10013,10014,2],[4624,2320,5,10,112,1024,5,10,96,5,10,96,131,5,10]),
ey ([w0,w94,w1,w2,w3,w4],[10004,10008,10002,10015,10013,10003,10006,3,10007,10009,10010,10016,10021,10033,16,30000],[648,2072,33,66,4108,256,32897,49154,16516,33,66,8212,67,33,1026]),
ey ([w0,w1,w95,w2,w3,w4],[10004,10005,10021,10003,10008,10010,10009,10002,10006,10007,10013,10017,17],[68,68,9,52,70,1024,9,48,2562,9,48,4226,273,9,50]),
ey ([w0,w1,w96,w2,w3,w4],[10004,10027,10005,10002,10009,10008,10006,10003,10007,10010,10012,10024,20],[18,18,19,18,14,1024,2305,96,12,4225,96,12,97,13,548]),
ey ([w0,w1,w48,w23,w3,w4],[10005,10002,10008,10003,10004,10006,24,10007,10009,10010,10013,10015,10016,30000,20,3],[4480,24,2048,36,3,24,1024,36,3,16384,36,3,8260,40961,517]),
ey ([w0,w1,w97,w23,w2,w3],[10004,10003,10008,10002,10005,10006,25,10007,10009,10010,10015,10016,10033,30000,17,3],[2432,24,1024,3,36,24,4096,3,36,16384,3,516,40961,8260,37]),
ey ([w0,w1,w2,w98,w3,w4],[10000,10009,10012,10019,10008,10005,10002,10006,10004,10010],[3,3,3,3,3,12,12,12,12,256,144,96,144,96,528]),
ey ([w0,w1,w2,w99,w3,w4],[10001,10007,10015,10021,10008,10005,10010,10004,10002,10003,10006,2,30000],[3,12,12,12,12,3,3,3,3,512,1040,288,80,6176,80]),
ey ([w0,w1,w2,w60,w3,w4],[10012,10019,10015,10021,10008,10005,10002,10006,10004,10010],[3,12,12,12,12,3,3,3,3,256,144,96,144,96,528]),
ey ([w0,w1,w2,w100,w3,w4],[10008,10005,10001,10007,10000,10009,10004,10002,10006,10010,10013,10015,30000,20,2],[12,48,2048,257,130,12,1024,257,130,8192,257,130,12289,20482,513]),
ey ([w0,w1,w2,w3,w4,w101],[10000,10009,10004,10008,10013,10029,10003,10010,10005,10006],[3,3,3,3,3,68,136,48,48,524,68,68,136,136,256]),
ey ([w0,w1,w2,w3,w4,w102],[10001,10007,10015,10021,10008,10004,10006,10005,10002,10003,10010,0,30000],[3,12,12,12,12,3,3,3,3,80,544,6176,1040,80,256]),
ey ([w0,w1,w2,w3,w4,w85],[10004,10015,10008,10013,10003,10011,10021,10010,10005,10006],[42,17,66,66,66,17,132,40,40,517,17,17,132,132,256]),
ey ([w0,w1,w2,w3,w4,w103],[10004,10008,10001,10007,10000,10009,10005,10002,10006,10010,10013,10015,30000,17,0],[12,49,258,48,2048,13,258,12,1024,259,193,20481,514,12290,8192]),
ey ([w0,w1,w2,w3,w79],[10026,10007,3,10006,10003,26,10004,10030,10002,10005,10008,10010,30000],[4227,212,1192,900,83,1035,771,1080,848,2344]),
ey ([w0,w1,w2,w3,w85],[10026,10028,10015,10003,10004,10002,10005,10008,16,10006,10021,10010,30000],[4103,1052,1668,1124,27,643,99,904,120,2464]),
ey ([w0,w1,w2,w3,w68,w69],[10006,10008,10002,10029,10021,3,10005,10003,10004,10028,10030,10033,16],[520,400,3,32,1044,520,3,2120,32,3,448,164,3,3,4164]),
ey ([w0,w1,w2,w56,w4],[10004,10015,10008,10013,10005,10002,10006,10003,10021,10029,10010,30000,10016],[6154,387,326,306,649,588,568,2117,177,3092]),
ey ([w0,w1,w73,w3,w4],[10019,10007,3,10010,10002,27,10005,10020,10003,10004,10006,10008,30000],[4227,900,2216,212,771,2059,83,1320,848,1080]),
ey ([w0,w1,w60,w3,w4],[10019,10023,10015,10003,10004,10002,10005,10008,19,10006,10021,10010,30000],[4103,1052,1668,1124,27,643,99,904,120,2464]),
ey ([w0,w1,w25,w26,w3,w4],[10010,10008,10003,10029,10021,3,10004,10002,10005,10020,10023,10031,19],[1032,32,532,3,400,2120,32,3,1032,4164,3,448,3,164,3]),
ey ([w1,w23,w2,w25,w3,w4],[10008,10005,10007,10027,10002,10006,10016,10021,10004,10009,10010,10013,10032,0],[2048,68,4612,33,18,8200,8712,137,138,256,33,18,33,18,1025]),
ey ([w1,w23,w2,w3,w4,w68],[10004,10008,10007,10021,10003,10010,10022,10032,10005,10006,10009,10013,10016,2],[2048,17,34,132,5124,73,74,8200,9224,515,17,17,34,34,256])]
set_option maxHeartbeats 0 in
noncomputable def s23_D4 : List StD := [
ey ([w104,w30,w0,w1,w2],[10007,10026,10009,10027,10004,10003,10008,10010,30000],[64,12,3,48,12,3,400,3,12,3]),
ey ([w105,w0,w1,w2,w3],[10007,10026,10000,10009,10008,10005,10002,10006,10010],[12,3,96,272,3,12,12,3,3,144]),
ey ([w74,w30,w0,w1,w2],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[544,12,3,208,12,3,304,3,12,3]),
ey ([w74,w32,w0,w1,w3],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[208,12,3,544,12,3,304,3,12,3]),
ey ([w74,w0,w1,w48,w3],[10007,10009,10004,10008,10005,10002,10006,10003,10010,10016],[50,49,132,264,515,134,74,133,73,76]),
ey ([w106,w0,w1,w2,w3],[10007,10026,10004,10015,10008,10010,10027,10003,10006],[72,3,132,48,3,132,56,3,3,276]),
ey ([w107,w0,w1,w2,w3],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[12,3,208,544,3,12,12,3,3,304]),
ey ([w108,w30,w0,w1,w4],[10007,10019,10009,10022,10005,10002,10006,10008,30000],[128,12,3,48,12,3,336,3,12,3]),
ey ([w109,w0,w1,w56,w4],[10015,10013,10005,10021,10029,10002,10006,10008,10010,10016],[9,18,64,36,515,9,9,18,18,388]),
ey ([w110,w0,w1,w2,w56],[10004,10015,10013,10021,10029,10003,10006,10008,10010,10016],[10,20,33,256,518,33,10,33,20,193]),
ey ([w111,w0,w1,w2,w4],[10007,10029,10000,10009,10004,10008,10002,10003,10006,10010],[12,3,304,544,3,12,12,3,3,144]),
ey ([w112,w0,w1,w2,w4],[10007,10029,10000,10009,10008,10005,10002,10006,10010],[12,3,144,272,3,12,12,3,3,96]),
ey ([w113,w30,w0,w1,w4],[10007,10009,10005,10002,10015,10003,10004,10008,10010,10006],[512,98,97,12,18,385,388,19,14,13]),
ey ([w114,w30,w0,w1,w2],[10007,10009,10004,10027,10002,10005,10026,10006,10008,10010],[512,50,49,52,10,65,388,65,10,65]),
ey ([w30,w32,w0,w1,w4],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[304,12,3,544,12,3,208,3,12,3]),
ey ([w30,w0,w1,w48,w4],[10007,10009,10004,10008,10005,10002,10006,10003,10010,10016],[74,73,76,264,515,134,50,133,49,132]),
ey ([w30,w0,w1,w97,w2],[10007,10009,10004,10008,10005,10002,10006,10027,10010,10024],[130,73,264,76,131,50,130,49,517,52]),
ey ([w115,w0,w1,w2,w4],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[12,3,304,544,3,12,12,3,3,208]),
ey ([w116,w0,w1,w2,w4],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[12,3,304,544,3,12,12,3,3,208]),
ey ([w117,w0,w1,w3,w4],[10007,10019,10000,10009,10004,10008,10002,10005,10006,10010],[12,3,304,208,3,12,12,3,3,544]),
ey ([w32,w0,w1,w97,w3],[10007,10009,10004,10008,10005,10002,10006,10033,10010,10015],[518,129,52,76,129,50,74,49,73,264]),
ey ([w118,w0,w1,w3,w4],[10007,10019,10004,10015,10008,10005,10002,10006,10009,10010],[268,3,148,100,3,152,104,3,3,528]),
ey ([w119,w0,w1,w3,w4],[10001,10007,10000,10009,10004,10008,10005,10002,10006,10010],[12,3,304,208,3,12,12,3,3,544]),
ey ([w12,w1,w2,w3,w79],[10009,10004,10008,10002,10006,10003,10007,10010],[64,34,20,9,34,20,9,22,9,133]),
ey ([w12,w1,w2,w3,w85],[10009,10004,10008,10002,10006,10003,10010,10028],[128,34,20,9,34,20,9,22,9,69]),
ey ([w12,w1,w2,w56,w4],[10009,10004,10005,10002,10006,10003,10010,10016],[128,34,17,12,34,17,12,17,34,65]),
ey ([w12,w1,w73,w3,w4],[10009,10008,10005,10002,10006,10003,10007,10010],[64,33,18,12,33,18,12,19,33,130]),
ey ([w12,w1,w60,w3,w4],[10009,10008,10005,10002,10006,10003,10010,10023],[128,33,18,12,33,18,12,19,33,66]),
ey ([w15,w0,w2,w56,w4],[10007,10004,10005,10002,10003,10008,10016,10023,10028],[64,18,33,12,18,33,12,131,18,261]),
ey ([w120,w0,w2,w3,w4],[10014,10001,10007,10034,10004,10008,10005,10002,10006,10010],[7,6,6,6,9,9,9,304,208,544]),
ey ([w120,w1,w2,w3,w4],[10014,10000,10009,10034,10004,10008,10005,10002,10006,10010],[7,6,6,6,9,9,9,304,208,544]),
ey ([w40,w0,w1,w3,w85],[10026,10028,10004,10015,10021,10008,10005,10002,10006,10010],[28,3,292,196,3,24,24,3,3,544]),
ey ([w40,w0,w1,w56,w4],[10004,10015,10008,10013,10005,10002,10006,10003,10010,10016],[129,129,69,129,522,70,50,68,56,260]),
ey ([w84,w0,w1,w2,w56],[10004,10015,10008,10013,10005,10002,10006,10003,10010,10016],[50,56,129,260,522,129,70,129,68,69]),
ey ([w84,w0,w1,w60,w3],[10019,10023,10004,10015,10021,10008,10005,10002,10006,10010],[24,3,196,544,3,28,24,3,3,292]),
ey ([w0,w1,w2,w3,w121],[10000,10009,10004,10012,10019,10008,10005,10002,10006,10010],[3,3,3,3,28,24,24,292,196,544]),
ey ([w0,w1,w2,w3,w122],[10026,10028,10004,10015,10021,10008,10005,10002,10006,10010],[3,28,24,24,3,3,3,292,196,544]),
ey ([w0,w1,w2,w3,w123],[10028,10015,10008,10005,10002,10006,10033,10027,10010],[65,130,38,26,65,37,25,36,24,260]),
ey ([w0,w1,w2,w124,w4],[10004,10015,10008,10013,10005,10002,10006,10003,10010,10016],[522,129,70,50,129,68,56,69,129,260]),
ey ([w0,w1,w2,w125,w4],[10004,10012,10019,10015,10021,10008,10005,10002,10006,10010],[6,25,24,24,7,6,6,289,193,544]),
ey ([w0,w1,w2,w56,w85],[10004,10015,10008,10013,10005,10002,10006,10003,10010,10016],[522,129,70,50,129,68,56,69,129,260]),
ey ([w0,w1,w2,w56,w126],[10004,10015,10013,10035,10003,10021,10002,10005,10008,10010,10016,30000],[1030,17,34,194,17,12,12,2561,17,256]),
ey ([w0,w1,w2,w127,w4],[10015,10008,10013,10005,10002,10006,10026,10027,10010,10032],[517,129,35,25,68,34,28,34,24,258]),
ey ([w0,w1,w2,w128,w4],[10004,10035,10015,10008,10002,10003,10006,10010,10016,10021,10033],[262,33,516,516,33,74,1042,73,33,136]),
ey ([w0,w1,w129,w3,w4],[10000,10009,10004,10019,10035,10008,10005,10002,10006,10010],[3,3,3,3,28,24,24,292,196,544]),
ey ([w0,w1,w130,w3,w4],[10019,10023,10004,10015,10021,10008,10005,10002,10006,10010],[3,28,24,24,3,3,3,292,196,544]),
ey ([w0,w1,w60,w3,w85],[10004,10035,10015,10008,10005,10002,10006,10003,10010,10016],[518,129,76,52,129,74,50,73,129,264]),
ey ([w0,w1,w60,w56,w4],[10004,10035,10015,10008,10005,10002,10006,10003,10010,10016],[518,129,76,52,129,74,50,73,129,264]),
ey ([w0,w1,w131,w3,w4],[10023,10004,10015,10008,10002,10013,10021,10005,10006,10010,10033],[33,70,68,68,33,33,1041,266,146,520]),
ey ([w0,w1,w56,w132,w4],[10035,10015,10005,10002,10006,10003,10004,10008,10013,10016,10021,30000],[515,1026,98,1026,257,97,13,128,2068,12]),
ey ([w0,w23,w2,w56,w4],[10007,10004,10005,10016,10019,10035,10032,10002,10009,10015,10023,10028],[512,74,265,132,50,49,52,1027,134,2053]),
ey ([w1,w23,w2,w3,w79],[10009,10004,10008,10007,10030,10006,10016,10027,10002,10010,10021,10035],[2048,74,36,257,146,1044,145,38,257,517]),
ey ([w1,w23,w2,w3,w85],[10009,10004,10008,10015,10021,10028,10006,10016,10002,10010,10035],[1024,162,68,257,26,28,25,70,257,517]),
ey ([w1,w23,w2,w56,w4],[10009,10004,10005,10015,10016,10021,10006,10032,10002,10010,10035],[1024,146,65,260,42,41,44,65,262,513]),
ey ([w1,w23,w73,w3,w4],[10009,10008,10005,10007,10020,10006,10021,10032,10002,10010,10022,10035],[2048,137,34,260,1041,82,84,35,261,514]),
ey ([w1,w23,w60,w3,w4],[10009,10008,10005,10015,10021,10023,10006,10032,10002,10010,10035],[1024,161,66,260,25,26,28,67,261,514])]
set_option maxHeartbeats 0 in
noncomputable def s23_D3 : List StD := [
ey ([w104,w108,w0,w1],[10007,10013,10009,10015,10003,10004],[48,12,3,12,3,3]),
ey ([w0,w1,w132,w126],[10003,10004,10035,10015,10013,10005,10006,10016],[140,3,104,3,20,3])]
def s23_D2 : List StD := []
theorem s23_I2 : LevelN true s23_T 2 s23_D2 := by intro s h; cases h
noncomputable def s23_q3 (i : Nat) : Bool := levelOK true s23_T s23_t 2 (s23_D2.map Prod.fst) ((s23_D3.drop (i*16)).take 16)
theorem s23_C3x0 : s23_q3 0 = true := by decide +kernel
theorem s23_I3 : LevelN true s23_T 3 s23_D3 := levelStep s23_B s23_W s23_I2 (chunks 16 s23_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s23_C3x0
  ))
noncomputable def s23_q4 (i : Nat) : Bool := levelOK true s23_T s23_t 3 (s23_D3.map Prod.fst) ((s23_D4.drop (i*16)).take 16)
theorem s23_C4x0 : s23_q4 0 = true := by decide +kernel
theorem s23_C4x1 : s23_q4 1 = true := by decide +kernel
theorem s23_C4x2 : s23_q4 2 = true := by decide +kernel
theorem s23_C4x3 : s23_q4 3 = true := by decide +kernel
theorem s23_I4 : LevelN true s23_T 4 s23_D4 := levelStep s23_B s23_W s23_I3 (chunks 16 s23_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s23_C4x0
  · exact s23_C4x1
  · exact s23_C4x2
  · exact s23_C4x3
  ))
noncomputable def s23_q5 (i : Nat) : Bool := levelOK true s23_T s23_t 4 (s23_D4.map Prod.fst) ((s23_D5.drop (i*16)).take 16)
theorem s23_C5x0 : s23_q5 0 = true := by decide +kernel
theorem s23_C5x1 : s23_q5 1 = true := by decide +kernel
theorem s23_C5x2 : s23_q5 2 = true := by decide +kernel
theorem s23_C5x3 : s23_q5 3 = true := by decide +kernel
theorem s23_C5x4 : s23_q5 4 = true := by decide +kernel
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := levelStep s23_B s23_W s23_I4 (chunks 16 s23_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s23_C5x0
  · exact s23_C5x1
  · exact s23_C5x2
  · exact s23_C5x3
  · exact s23_C5x4
  ))
noncomputable def s23_q6 (i : Nat) : Bool := levelOK true s23_T s23_t 5 (s23_D5.map Prod.fst) ((s23_D6.drop (i*16)).take 16)
theorem s23_C6x0 : s23_q6 0 = true := by decide +kernel
theorem s23_I6 : LevelN true s23_T 6 s23_D6 := levelStep s23_B s23_W s23_I5 (chunks 16 s23_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s23_C6x0
  ))
noncomputable def s23_q7 (i : Nat) : Bool := levelOK true s23_T s23_t 6 (s23_D6.map Prod.fst) ((s23_D7.drop (i*16)).take 16)
theorem s23_C7x0 : s23_q7 0 = true := by decide +kernel
theorem s23_I7 : LevelN true s23_T 7 s23_D7 := levelStep s23_B s23_W s23_I6 (chunks 16 s23_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s23_C7x0
  ))
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_I7 (by decide +kernel)
def s999_T : Nat := dbl 0xeae8eac8eae8c888
def s999_R : List Nat := [0, 1, 2, 3, 4, 5]
def s999_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21),(5,6,38)]
theorem s999_B : baseOK s999_T s999_R s999_E = true := by decide +kernel
theorem s999_S0 : SliceN true s999_R s999_T (dbl 0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s999_B s23_B s23_L (by decide +kernel)
def s999_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5])]
theorem s999_Y : ∀ s ∈ s999_Z, SliceN true s999_R s999_T s := by
  unfold s999_Z
  simp only [List.forall_mem_cons]
  exact ⟨s999_S0,by simp⟩
def s999_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def s999_t : Tabs := (s999_C.map (mkCut true s999_Z),[(14,10),(53,49)],[],[[]])
theorem s999_W : TabsP true s999_R s999_T s999_t := ⟨cutsGood s999_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def s999_D8 : List StD := [
ey ([w0,w1,w2,w3,w4,w5],[0,10000,10001,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39],[57,7,960,15360,245760,7,3932160,62914560,1006632960,7,7,7,16106127360,257698037760,4123168604160])]
def s999_D7 : List StD := []
theorem s999_I7 : LevelN true s999_T 7 s999_D7 := by intro s h; cases h
noncomputable def s999_q8 (i : Nat) : Bool := levelOK true s999_T s999_t 7 (s999_D7.map Prod.fst) ((s999_D8.drop (i*16)).take 16)
theorem s999_C8x0 : s999_q8 0 = true := by decide +kernel
theorem s999_I8 : LevelN true s999_T 8 s999_D8 := levelStep s999_B s999_W s999_I7 (chunks 16 s999_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s999_C8x0
  ))
theorem s999_L : LowN true s999_R s999_T 9 := lowSearch s999_B s999_I8 (by decide +kernel)
def m26_T : Nat := dbl 0xe8e8e8e8e8e8e8e8
def m26_R : List Nat := [0, 1, 2]
def m26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem m26_B : baseOK m26_T m26_R m26_E = true := by decide +kernel
def m26_Z : List SliceD := []
theorem m26_Y : ∀ s ∈ m26_Z, SliceN false m26_R m26_T s := by
  intro s h
  cases h
def m26_C : List (Nat × List (Nat × Nat × Nat)) := []
def m26_t : Tabs := (m26_C.map (mkCut false m26_Z),[(3,1),(5,4),(6,2),(3,2),(5,1),(6,4)],[],[[]])
theorem m26_W : TabsP false m26_R m26_T m26_t := ⟨cutsGood m26_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m26_D3 : List StD := [
ey ([w0,w1,w2],[10000,10001,10002,10003,10004,10005],[43,30,53])]
def m26_D2 : List StD := []
theorem m26_I2 : LevelN false m26_T 2 m26_D2 := by intro s h; cases h
noncomputable def m26_q3 (i : Nat) : Bool := levelOK false m26_T m26_t 2 (m26_D2.map Prod.fst) ((m26_D3.drop (i*16)).take 16)
theorem m26_C3x0 : m26_q3 0 = true := by decide +kernel
theorem m26_I3 : LevelN false m26_T 3 m26_D3 := levelStep m26_B m26_W m26_I2 (chunks 16 m26_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m26_C3x0
  ))
theorem m26_L : LowN false m26_R m26_T 4 := lowSearch m26_B m26_I3 (by decide +kernel)
def m24_T : Nat := dbl 0xece8ece8ece8ece8
def m24_R : List Nat := [0, 1, 2, 3]
def m24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem m24_B : baseOK m24_T m24_R m24_E = true := by decide +kernel
theorem m24_S0 : SliceN false m24_R m24_T (dbl 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) m24_B m26_B m26_L (by decide +kernel)
def m24_Z : List SliceD := [(dbl 0xff00ff00ff00ff,4,[0, 1, 2])]
theorem m24_Y : ∀ s ∈ m24_Z, SliceN false m24_R m24_T s := by
  unfold m24_Z
  simp only [List.forall_mem_cons]
  exact ⟨m24_S0,by simp⟩
def m24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def m24_t : Tabs := (m24_C.map (mkCut false m24_Z),[],[],[[]])
theorem m24_W : TabsP false m24_R m24_T m24_t := ⟨cutsGood m24_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m24_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def m24_D3 : List StD := []
theorem m24_I3 : LevelN false m24_T 3 m24_D3 := by intro s h; cases h
noncomputable def m24_q4 (i : Nat) : Bool := levelOK false m24_T m24_t 3 (m24_D3.map Prod.fst) ((m24_D4.drop (i*16)).take 16)
theorem m24_C4x0 : m24_q4 0 = true := by decide +kernel
theorem m24_I4 : LevelN false m24_T 4 m24_D4 := levelStep m24_B m24_W m24_I3 (chunks 16 m24_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m24_C4x0
  ))
theorem m24_L : LowN false m24_R m24_T 5 := lowSearch m24_B m24_I4 (by decide +kernel)
def m28_T : Nat := dbl 0xecc8ecc8ecc8ecc8
def m28_R : List Nat := [0, 1, 2, 3]
def m28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem m28_B : baseOK m28_T m28_R m28_E = true := by decide +kernel
def m28_Z : List SliceD := []
theorem m28_Y : ∀ s ∈ m28_Z, SliceN false m28_R m28_T s := by
  intro s h
  cases h
def m28_C : List (Nat × List (Nat × Nat × Nat)) := []
def m28_t : Tabs := (m28_C.map (mkCut false m28_Z),[(3,5),(10,2),(13,12),(3,2),(13,5),(6,2),(13,9),(6,12)],[(6,9,2,13,4,10),(6,9,2,13,5,3),(10,5,2,13,8,3),(3,12,2,13,5,6),(3,12,2,13,9,6)],[[]])
theorem m28_W : TabsP false m28_R m28_T m28_t := ⟨cutsGood m28_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m28_D5 : List StD := [
ey ([w0,w1,w2,w3],[10000,10001,10002,10003,10004,10005,10006,10007,20000,20002,20003,20001,20004],[2445,620,286,1633,4242,1138])]
def m28_D4 : List StD := []
theorem m28_I4 : LevelN false m28_T 4 m28_D4 := by intro s h; cases h
noncomputable def m28_q5 (i : Nat) : Bool := levelOK false m28_T m28_t 4 (m28_D4.map Prod.fst) ((m28_D5.drop (i*16)).take 16)
theorem m28_C5x0 : m28_q5 0 = true := by decide +kernel
theorem m28_I5 : LevelN false m28_T 5 m28_D5 := levelStep m28_B m28_W m28_I4 (chunks 16 m28_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m28_C5x0
  ))
theorem m28_L : LowN false m28_R m28_T 6 := lowSearch m28_B m28_I5 (by decide +kernel)
def m29_T : Nat := dbl 0xeec8eec8eec8eec8
def m29_R : List Nat := [0, 1, 2, 3]
def m29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem m29_B : baseOK m29_T m29_R m29_E = true := by decide +kernel
theorem m29_S0 : SliceN false m29_R m29_T (dbl 0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) m29_B m26_B m26_L (by decide +kernel)
def m29_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f,4,[0, 1, 3])]
theorem m29_Y : ∀ s ∈ m29_Z, SliceN false m29_R m29_T s := by
  unfold m29_Z
  simp only [List.forall_mem_cons]
  exact ⟨m29_S0,by simp⟩
def m29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def m29_t : Tabs := (m29_C.map (mkCut false m29_Z),[],[],[[]])
theorem m29_W : TabsP false m29_R m29_T m29_t := ⟨cutsGood m29_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m29_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def m29_D3 : List StD := []
theorem m29_I3 : LevelN false m29_T 3 m29_D3 := by intro s h; cases h
noncomputable def m29_q4 (i : Nat) : Bool := levelOK false m29_T m29_t 3 (m29_D3.map Prod.fst) ((m29_D4.drop (i*16)).take 16)
theorem m29_C4x0 : m29_q4 0 = true := by decide +kernel
theorem m29_I4 : LevelN false m29_T 4 m29_D4 := levelStep m29_B m29_W m29_I3 (chunks 16 m29_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m29_C4x0
  ))
theorem m29_L : LowN false m29_R m29_T 5 := lowSearch m29_B m29_I4 (by decide +kernel)
def m23_T : Nat := dbl 0xeeeceec8eeeceec8
def m23_R : List Nat := [0, 1, 2, 3, 4]
def m23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18)]
theorem m23_B : baseOK m23_T m23_R m23_E = true := by decide +kernel
theorem m23_S0 : SliceN false m23_R m23_T (dbl 0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) m23_B m24_B m24_L (by decide +kernel)
theorem m23_S1 : SliceN false m23_R m23_T (dbl 0xff00ff00ff00ff,6,[0, 1, 2, 4]) := mkSlice (w:=0) m23_B m28_B m28_L (by decide +kernel)
theorem m23_S2 : SliceN false m23_R m23_T (dbl 0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) m23_B m29_B m29_L (by decide +kernel)
theorem m23_S3 : SliceN false m23_R m23_T (dbl 0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) m23_B m26_B m26_L (by decide +kernel)
def m23_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]),(dbl 0xff00ff00ff00ff,6,[0, 1, 2, 4]),(dbl 0xffff0000ffff,5,[0, 1, 2, 3]),(dbl 0xf0f00000f0f,4,[0, 1, 3])]
theorem m23_Y : ∀ s ∈ m23_Z, SliceN false m23_R m23_T s := by
  unfold m23_Z
  simp only [List.forall_mem_cons]
  exact ⟨m23_S0,m23_S1,m23_S2,m23_S3,by simp⟩
def m23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,1,2)])]
def m23_t : Tabs := (m23_C.map (mkCut false m23_Z),[(9,28),(10,28),(21,5),(6,2),(9,5),(21,17),(3,1),(9,17),(18,2),(3,2),(10,2),(6,5),(18,28),(6,28)],[(6,17,2,21,4,18),(10,5,2,9,8,3),(6,17,2,21,5,18),(18,5,2,21,17,3),(10,5,2,9,12,3),(10,17,2,9,8,18),(6,17,2,21,20,3),(10,5,2,9,8,6)],[[]])
theorem m23_W : TabsP false m23_R m23_T m23_t := ⟨cutsGood m23_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m23_D7 : List StD := [
ey ([w0,w1,w2,w3,w4],[10000,10001,10002,1,10003,10004,10005,10006,10007,10008,30000,0,10009,10010,2,3],[5251,3153,12329,17925,3154,8362,17926,56,33364,268])]
set_option maxHeartbeats 0 in
noncomputable def m23_D6 : List StD := [
ey ([w18,w0,w1,w2,w3,w4],[10001,20000,10000,10003,10004,10002,10008,10010,10005,10007,10011,30000,3,1,20001,20002],[0,0,18442,2066,2082,33792,268,150,100,265,1169,97,26,360,546]),
ey ([w0,w1,w23,w2,w3,w4],[20002,10003,10008,10006,10010,10002,10004,20003,10005,10007,10011,3,1],[1025,0,386,81,37,0,1290,89,45,2178,4113,2053,67,294,517]),
ey ([w0,w1,w2,w25,w3,w4],[20003,10012,3,10002,10004,10010,10008,10006,10007,20005,20004],[643,5,0,49,584,1026,515,50,202,0,17,584,49,584,265]),
ey ([w0,w1,w2,w26,w3,w4],[10000,20004,10001,10008,4,10004,10009,10002,10007,10010,1,2],[71,3,3,609,137,6,0,564,140,0,48,138,48,2058,280]),
ey ([w0,w1,w2,w3,w4,w68],[20002,10013,3,10004,10005,10010,10003,10006,10007,20007,20006],[131,592,41,5,0,210,42,1026,515,25,592,592,257,41]),
ey ([w0,w1,w2,w3,w4,w69],[20006,10000,10003,10007,3,10009,10013,10004,10005,10010],[99,262,554,3,3,340,584,65,0,133,276,20,9,9])]
set_option maxHeartbeats 0 in
noncomputable def m23_D5 : List StD := [
ey ([w0,w1,w2,w3,w85],[10001,10000,20002,10003,10004,10002,10008,10010,10005,10007,10011],[1030,266,150,98,265,1169,97,28,360,548]),
ey ([w0,w1,w2,w56,w4],[10001,10000,20002,10003,10004,10002,10008,10010,10005,10007,10011],[1030,266,150,98,265,1169,97,28,360,548]),
ey ([w0,w1,w60,w3,w4],[10001,10000,20002,10003,10004,10002,10008,10010,10005,10007,10011],[1030,266,150,98,265,1169,97,28,360,548])]
def m23_D4 : List StD := []
theorem m23_I4 : LevelN false m23_T 4 m23_D4 := by intro s h; cases h
noncomputable def m23_q5 (i : Nat) : Bool := levelOK false m23_T m23_t 4 (m23_D4.map Prod.fst) ((m23_D5.drop (i*16)).take 16)
theorem m23_C5x0 : m23_q5 0 = true := by decide +kernel
theorem m23_I5 : LevelN false m23_T 5 m23_D5 := levelStep m23_B m23_W m23_I4 (chunks 16 m23_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m23_C5x0
  ))
noncomputable def m23_q6 (i : Nat) : Bool := levelOK false m23_T m23_t 5 (m23_D5.map Prod.fst) ((m23_D6.drop (i*16)).take 16)
theorem m23_C6x0 : m23_q6 0 = true := by decide +kernel
theorem m23_I6 : LevelN false m23_T 6 m23_D6 := levelStep m23_B m23_W m23_I5 (chunks 16 m23_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m23_C6x0
  ))
noncomputable def m23_q7 (i : Nat) : Bool := levelOK false m23_T m23_t 6 (m23_D6.map Prod.fst) ((m23_D7.drop (i*16)).take 16)
theorem m23_C7x0 : m23_q7 0 = true := by decide +kernel
theorem m23_I7 : LevelN false m23_T 7 m23_D7 := levelStep m23_B m23_W m23_I6 (chunks 16 m23_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m23_C7x0
  ))
theorem m23_L : LowN false m23_R m23_T 8 := lowSearch m23_B m23_I7 (by decide +kernel)
def m33_T : Nat := dbl 0xe8c8e8c8e8c8e8c8
def m33_R : List Nat := [0, 1, 2, 3]
def m33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem m33_B : baseOK m33_T m33_R m33_E = true := by decide +kernel
theorem m33_S0 : SliceN false m33_R m33_T (dbl 0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) m33_B m26_B m26_L (by decide +kernel)
def m33_Z : List SliceD := [(dbl 0xff00ff00ff00ff00,4,[0, 1, 2])]
theorem m33_Y : ∀ s ∈ m33_Z, SliceN false m33_R m33_T s := by
  unfold m33_Z
  simp only [List.forall_mem_cons]
  exact ⟨m33_S0,by simp⟩
def m33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def m33_t : Tabs := (m33_C.map (mkCut false m33_Z),[],[],[[]])
theorem m33_W : TabsP false m33_R m33_T m33_t := ⟨cutsGood m33_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m33_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def m33_D3 : List StD := []
theorem m33_I3 : LevelN false m33_T 3 m33_D3 := by intro s h; cases h
noncomputable def m33_q4 (i : Nat) : Bool := levelOK false m33_T m33_t 3 (m33_D3.map Prod.fst) ((m33_D4.drop (i*16)).take 16)
theorem m33_C4x0 : m33_q4 0 = true := by decide +kernel
theorem m33_I4 : LevelN false m33_T 4 m33_D4 := levelStep m33_B m33_W m33_I3 (chunks 16 m33_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m33_C4x0
  ))
theorem m33_L : LowN false m33_R m33_T 5 := lowSearch m33_B m33_I4 (by decide +kernel)
def m30_T : Nat := dbl 0xe8c8e888e8c8e888
def m30_R : List Nat := [0, 1, 2, 3, 4]
def m30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22)]
theorem m30_B : baseOK m30_T m30_R m30_E = true := by decide +kernel
theorem m30_S0 : SliceN false m30_R m30_T (dbl 0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) m30_B m33_B m33_L (by decide +kernel)
theorem m30_S1 : SliceN false m30_R m30_T (dbl 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) m30_B m24_B m24_L (by decide +kernel)
theorem m30_S2 : SliceN false m30_R m30_T (dbl 0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) m30_B m26_B m26_L (by decide +kernel)
def m30_Z : List SliceD := [(dbl 0xffff0000ffff0000,5,[0, 1, 2, 3]),(dbl 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]),(dbl 0xff000000ff00,4,[0, 1, 2])]
theorem m30_Y : ∀ s ∈ m30_Z, SliceN false m30_R m30_T s := by
  unfold m30_Z
  simp only [List.forall_mem_cons]
  exact ⟨m30_S0,m30_S1,m30_S2,by simp⟩
def m30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def m30_t : Tabs := (m30_C.map (mkCut false m30_Z),[(22,21),(3,2),(13,5),(13,9),(22,18),(13,12),(14,6)],[(14,21,6,13,12,22),(22,9,18,13,21,3)],[[]])
theorem m30_W : TabsP false m30_R m30_T m30_t := ⟨cutsGood m30_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m30_D6 : List StD := [
ey ([w0,w1,w2,w3,w4],[10000,0,10001,2,1,20000,10002,10003,10004,20001,10005,10006],[1573,1444,3652,14,401,2121,11,464,400,74])]
def m30_D5 : List StD := []
theorem m30_I5 : LevelN false m30_T 5 m30_D5 := by intro s h; cases h
noncomputable def m30_q6 (i : Nat) : Bool := levelOK false m30_T m30_t 5 (m30_D5.map Prod.fst) ((m30_D6.drop (i*16)).take 16)
theorem m30_C6x0 : m30_q6 0 = true := by decide +kernel
theorem m30_I6 : LevelN false m30_T 6 m30_D6 := levelStep m30_B m30_W m30_I5 (chunks 16 m30_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m30_C6x0
  ))
theorem m30_L : LowN false m30_R m30_T 7 := lowSearch m30_B m30_I6 (by decide +kernel)
def m36_T : Nat := dbl 0xeac8c888eac8c888
def m36_R : List Nat := [0, 1, 2, 3, 4]
def m36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,6,22)]
theorem m36_B : baseOK m36_T m36_R m36_E = true := by decide +kernel
theorem m36_S0 : SliceN false m36_R m36_T (dbl 0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) m36_B m28_B m28_L (by decide +kernel)
def m36_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4])]
theorem m36_Y : ∀ s ∈ m36_Z, SliceN false m36_R m36_T s := by
  unfold m36_Z
  simp only [List.forall_mem_cons]
  exact ⟨m36_S0,by simp⟩
def m36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[])]
def m36_t : Tabs := (m36_C.map (mkCut false m36_Z),[],[],[[]])
theorem m36_W : TabsP false m36_R m36_T m36_t := ⟨cutsGood m36_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m36_D6 : List StD := [
ey ([w0,w1,w2,w3,w4],[6,0,1,2,3,4,5],[1,1,1,1,1,1,1,1,1,1])]
def m36_D5 : List StD := []
theorem m36_I5 : LevelN false m36_T 5 m36_D5 := by intro s h; cases h
noncomputable def m36_q6 (i : Nat) : Bool := levelOK false m36_T m36_t 5 (m36_D5.map Prod.fst) ((m36_D6.drop (i*16)).take 16)
theorem m36_C6x0 : m36_q6 0 = true := by decide +kernel
theorem m36_I6 : LevelN false m36_T 6 m36_D6 := levelStep m36_B m36_W m36_I5 (chunks 16 m36_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m36_C6x0
  ))
theorem m36_L : LowN false m36_R m36_T 7 := lowSearch m36_B m36_I6 (by decide +kernel)
def m32_T : Nat := dbl 0xe888e888e888e888
def m32_R : List Nat := [0, 1, 2, 3]
def m32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem m32_B : baseOK m32_T m32_R m32_E = true := by decide +kernel
theorem m32_S0 : SliceN false m32_R m32_T (dbl 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) m32_B m26_B m26_L (by decide +kernel)
def m32_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3])]
theorem m32_Y : ∀ s ∈ m32_Z, SliceN false m32_R m32_T s := by
  unfold m32_Z
  simp only [List.forall_mem_cons]
  exact ⟨m32_S0,by simp⟩
def m32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def m32_t : Tabs := (m32_C.map (mkCut false m32_Z),[],[],[[]])
theorem m32_W : TabsP false m32_R m32_T m32_t := ⟨cutsGood m32_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m32_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def m32_D3 : List StD := []
theorem m32_I3 : LevelN false m32_T 3 m32_D3 := by intro s h; cases h
noncomputable def m32_q4 (i : Nat) : Bool := levelOK false m32_T m32_t 3 (m32_D3.map Prod.fst) ((m32_D4.drop (i*16)).take 16)
theorem m32_C4x0 : m32_q4 0 = true := by decide +kernel
theorem m32_I4 : LevelN false m32_T 4 m32_D4 := levelStep m32_B m32_W m32_I3 (chunks 16 m32_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m32_C4x0
  ))
theorem m32_L : LowN false m32_R m32_T 5 := lowSearch m32_B m32_I4 (by decide +kernel)
def m38_T : Nat := dbl 0xeae8eae8eae8eae8
def m38_R : List Nat := [0, 1, 2, 3]
def m38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m38_B : baseOK m38_T m38_R m38_E = true := by decide +kernel
theorem m38_S0 : SliceN false m38_R m38_T (dbl 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) m38_B m26_B m26_L (by decide +kernel)
def m38_Z : List SliceD := [(dbl 0xff00ff00ff00ff,4,[0, 1, 2])]
theorem m38_Y : ∀ s ∈ m38_Z, SliceN false m38_R m38_T s := by
  unfold m38_Z
  simp only [List.forall_mem_cons]
  exact ⟨m38_S0,by simp⟩
def m38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def m38_t : Tabs := (m38_C.map (mkCut false m38_Z),[],[],[[]])
theorem m38_W : TabsP false m38_R m38_T m38_t := ⟨cutsGood m38_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m38_D4 : List StD := [
ey ([w0,w1,w2,w3],[0],[1,1,1,1,1,1])]
def m38_D3 : List StD := []
theorem m38_I3 : LevelN false m38_T 3 m38_D3 := by intro s h; cases h
noncomputable def m38_q4 (i : Nat) : Bool := levelOK false m38_T m38_t 3 (m38_D3.map Prod.fst) ((m38_D4.drop (i*16)).take 16)
theorem m38_C4x0 : m38_q4 0 = true := by decide +kernel
theorem m38_I4 : LevelN false m38_T 4 m38_D4 := levelStep m38_B m38_W m38_I3 (chunks 16 m38_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m38_C4x0
  ))
theorem m38_L : LowN false m38_R m38_T 5 := lowSearch m38_B m38_I4 (by decide +kernel)
def m35_T : Nat := dbl 0xeac8eac8eac8eac8
def m35_R : List Nat := [0, 1, 2, 3]
def m35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem m35_B : baseOK m35_T m35_R m35_E = true := by decide +kernel
def m35_Z : List SliceD := []
theorem m35_Y : ∀ s ∈ m35_Z, SliceN false m35_R m35_T s := by
  intro s h
  cases h
def m35_C : List (Nat × List (Nat × Nat × Nat)) := []
def m35_t : Tabs := (m35_C.map (mkCut false m35_Z),[(3,5),(9,12),(6,10),(3,2),(6,12)],[],[[]])
theorem m35_W : TabsP false m35_R m35_T m35_t := ⟨cutsGood m35_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m35_D3 : List StD := [
ey ([w0,w1,w2,w3],[10000,10001,10002,10003,10004],[3,2,10,1,16,4])]
def m35_D2 : List StD := []
theorem m35_I2 : LevelN false m35_T 2 m35_D2 := by intro s h; cases h
noncomputable def m35_q3 (i : Nat) : Bool := levelOK false m35_T m35_t 2 (m35_D2.map Prod.fst) ((m35_D3.drop (i*16)).take 16)
theorem m35_C3x0 : m35_q3 0 = true := by decide +kernel
theorem m35_I3 : LevelN false m35_T 3 m35_D3 := levelStep m35_B m35_W m35_I2 (chunks 16 m35_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m35_C3x0
  ))
theorem m35_L : LowN false m35_R m35_T 4 := lowSearch m35_B m35_I3 (by decide +kernel)
def m37_T : Nat := dbl 0xeae8c888eae8c888
def m37_R : List Nat := [0, 1, 2, 3, 4]
def m37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem m37_B : baseOK m37_T m37_R m37_E = true := by decide +kernel
theorem m37_S0 : SliceN false m37_R m37_T (dbl 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) m37_B m29_B m29_L (by decide +kernel)
theorem m37_S1 : SliceN false m37_R m37_T (dbl 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) m37_B m32_B m32_L (by decide +kernel)
theorem m37_S2 : SliceN false m37_R m37_T (dbl 0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) m37_B m38_B m38_L (by decide +kernel)
theorem m37_S3 : SliceN false m37_R m37_T (dbl 0xff00ff00ff00ff00,4,[0, 1, 2, 4]) := mkSlice (w:=8) m37_B m35_B m35_L (by decide +kernel)
def m37_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]),(dbl 0xff00ff00ff00ff,5,[0, 1, 2, 4]),(dbl 0xffff0000ffff0000,5,[0, 1, 2, 3]),(dbl 0xff00ff00ff00ff00,4,[0, 1, 2, 4])]
theorem m37_Y : ∀ s ∈ m37_Z, SliceN false m37_R m37_T s := by
  unfold m37_Z
  simp only [List.forall_mem_cons]
  exact ⟨m37_S0,m37_S1,m37_S2,m37_S3,by simp⟩
def m37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def m37_t : Tabs := (m37_C.map (mkCut false m37_Z),[(3,13),(3,26),(14,26),(21,13),(21,17),(14,6),(14,28),(25,17),(22,6),(21,20),(25,9),(22,28),(25,26),(3,6),(22,26),(3,17),(25,28),(14,13),(25,5),(25,13)],[(3,20,1,22,2,21),(14,17,6,25,10,21),(22,13,6,21,20,14),(25,6,9,22,17,14),(14,17,6,25,12,3),(25,6,17,14,24,3),(21,10,17,14,20,3)],[[]])
theorem m37_W : TabsP false m37_R m37_T m37_t := ⟨cutsGood m37_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m37_D7 : List StD := [
ey ([w0,w1,w2,w3,w4],[10000,10001,10002,10003,10004,10005,10006,10007,30000,10008,0,1,2,10009,10010],[8515,9494,2466,4874,1301,2465,4936,3252,17676,6312])]
set_option maxHeartbeats 0 in
noncomputable def m37_D6 : List StD := [
ey ([w18,w0,w1,w2,w3,w4],[10002,20001,10003,20002,10011,10004,10005,10012,10008,20000,0,1,2,30000,3],[0,0,1033,8264,4102,130,169,200,390,57,82,278,105,13,70]),
ey ([w19,w0,w1,w2,w3,w4],[10000,20002,10001,10007,10002,10006,10003,20003,10008,10013,2,30000],[0,129,0,2058,1472,39,514,14,324,145,137,352,26,82,74]),
ey ([w133,w0,w1,w2,w3,w4],[10000,10005,10014,20001,10001,10004,20004,2,10002,10006,10007,10008,10015,20002,20003],[0,4104,100,9218,0,537,116,1042,24,37,1027,2568,1030,2368,3202]),
ey ([w0,w21,w1,w2,w3,w4],[10001,10007,10003,20003,10000,10008,20005,0,10004,10005,10009,10010,10013,20000,20001,3],[4104,1049,4360,515,37,0,0,41474,100,24,530,116,898,2372,518]),
ey ([w0,w134,w1,w2,w3,w4],[10001,10002,10000,20001,10005,10003,10004,10006,10007,10010,10013,0,30000,3],[9,141,1090,273,41,0,2058,12312,0,70,276,136,338,546,304]),
ey ([w0,w1,w23,w2,w3,w4],[10002,10003,20001,10000,10001,10004,20003,10005,10007,10010,10012,10015,30000,1],[1028,0,113,400,22,0,41,392,2054,4161,8324,4102,417,515,386]),
ey ([w0,w1,w135,w2,w3,w4],[10006,10001,20004,10007,20000,10009,10005,20005,10000,10002,30000],[291,38,550,74,6,129,896,328,129,0,1048,0,600,516,88]),
ey ([w0,w1,w2,w3,w27,w4],[10001,10015,10008,20002,3,10002,10004,10011,10003,10007,10014,20001,20006],[139,105,9,0,261,226,656,6272,262,1544,1032,44,0,776,6404]),
ey ([w0,w1,w2,w3,w28,w4],[10016,10000,10004,3,10008,10010,20006,1,10002,10003,10009,20002,20003],[2115,261,1097,7169,113,262,66,0,114,396,6404,304,0,576,576])]
set_option maxHeartbeats 0 in
noncomputable def m37_D5 : List StD := [
ey ([w0,w1,w48,w3,w4],[10000,10001,10002,10003,10004,10005,10007,10008,10012,10010,10013,10015,10017],[4352,1044,98,138,21,97,2184,116,524,104]),
ey ([w0,w1,w97,w2,w3],[10000,10001,10002,10003,10004,10005,10007,10008,10017,10010,10012,10013,10015],[1280,138,2068,98,4232,21,97,524,104,116]),
ey ([w0,w1,w2,w56,w4],[10000,10016,10002,10003,10007,10005,10008,10004,10011,10001,10009,10010],[771,134,1074,584,133,304,329,180,2060,56]),
ey ([w0,w1,w2,w136,w4],[10001,10000,10018,10014,20003,10007,10006,10005,10002,10008,10013],[83,1048,161,517,26,162,580,168,260,676]),
ey ([w0,w1,w2,w137,w4],[10000,10001,10002,10005,20001,10003,10004,10006,10007,10010,10013],[147,1092,266,50,69,265,176,332,548,296]),
ey ([w0,w1,w2,w138,w4],[10006,10013,20004,10007,10019,3,10005,20005,10000,10009],[771,6,586,534,384,328,145,104,20,120])]
def m37_D4 : List StD := []
theorem m37_I4 : LevelN false m37_T 4 m37_D4 := by intro s h; cases h
noncomputable def m37_q5 (i : Nat) : Bool := levelOK false m37_T m37_t 4 (m37_D4.map Prod.fst) ((m37_D5.drop (i*16)).take 16)
theorem m37_C5x0 : m37_q5 0 = true := by decide +kernel
theorem m37_I5 : LevelN false m37_T 5 m37_D5 := levelStep m37_B m37_W m37_I4 (chunks 16 m37_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m37_C5x0
  ))
noncomputable def m37_q6 (i : Nat) : Bool := levelOK false m37_T m37_t 5 (m37_D5.map Prod.fst) ((m37_D6.drop (i*16)).take 16)
theorem m37_C6x0 : m37_q6 0 = true := by decide +kernel
theorem m37_I6 : LevelN false m37_T 6 m37_D6 := levelStep m37_B m37_W m37_I5 (chunks 16 m37_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m37_C6x0
  ))
noncomputable def m37_q7 (i : Nat) : Bool := levelOK false m37_T m37_t 6 (m37_D6.map Prod.fst) ((m37_D7.drop (i*16)).take 16)
theorem m37_C7x0 : m37_q7 0 = true := by decide +kernel
theorem m37_I7 : LevelN false m37_T 7 m37_D7 := levelStep m37_B m37_W m37_I6 (chunks 16 m37_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m37_C7x0
  ))
theorem m37_L : LowN false m37_R m37_T 8 := lowSearch m37_B m37_I7 (by decide +kernel)
def m9_T : Nat := dbl 0xece0ece0ece0ece0
def m9_R : List Nat := [0, 1, 2, 3]
def m9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := by decide +kernel
def m9_Z : List SliceD := []
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  intro s h
  cases h
def m9_C : List (Nat × List (Nat × Nat × Nat)) := []
def m9_t : Tabs := (m9_C.map (mkCut false m9_Z),[(5,3),(5,12),(6,12),(5,9),(6,2),(10,9)],[],[[]])
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGood m9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m9_D3 : List StD := [
ey ([w0,w1,w2,w3],[10000,10001,10002,10003,10004,10005],[32,17,2,1,4,8])]
def m9_D2 : List StD := []
theorem m9_I2 : LevelN false m9_T 2 m9_D2 := by intro s h; cases h
noncomputable def m9_q3 (i : Nat) : Bool := levelOK false m9_T m9_t 2 (m9_D2.map Prod.fst) ((m9_D3.drop (i*16)).take 16)
theorem m9_C3x0 : m9_q3 0 = true := by decide +kernel
theorem m9_I3 : LevelN false m9_T 3 m9_D3 := levelStep m9_B m9_W m9_I2 (chunks 16 m9_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m9_C3x0
  ))
theorem m9_L : LowN false m9_R m9_T 4 := lowSearch m9_B m9_I3 (by decide +kernel)
def m999_T : Nat := dbl 0xeae8eac8eae8c888
def m999_R : List Nat := [0, 1, 2, 3, 4, 5]
def m999_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21),(5,6,38)]
theorem m999_B : baseOK m999_T m999_R m999_E = true := by decide +kernel
theorem m999_S0 : SliceN false m999_R m999_T (dbl 0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) m999_B m23_B m23_L (by decide +kernel)
theorem m999_S1 : SliceN false m999_R m999_T (dbl 0xff00ff00ff00ff,7,[0, 1, 2, 4, 5]) := mkSlice (w:=0) m999_B m30_B m30_L (by decide +kernel)
theorem m999_S2 : SliceN false m999_R m999_T (dbl 0xffff0000ffff,7,[0, 1, 2, 3, 5]) := mkSlice (w:=0) m999_B m36_B m36_L (by decide +kernel)
theorem m999_S3 : SliceN false m999_R m999_T (dbl 0xffffffff,8,[0, 1, 2, 3, 4]) := mkSlice (w:=0) m999_B m37_B m37_L (by decide +kernel)
theorem m999_S4 : SliceN false m999_R m999_T (dbl 0xffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) m999_B m38_B m38_L (by decide +kernel)
theorem m999_S5 : SliceN false m999_R m999_T (dbl 0x2222222222222222,4,[2, 3, 4, 5]) := mkSlice (w:=1) m999_B m9_B m9_L (by decide +kernel)
theorem m999_S6 : SliceN false m999_R m999_T (dbl 0xff0000,4,[0, 1, 2]) := mkSlice (w:=16) m999_B m26_B m26_L (by decide +kernel)
theorem m999_S7 : SliceN false m999_R m999_T (dbl 0xffff000000000000,5,[0, 1, 2, 3]) := mkSlice (w:=48) m999_B m38_B m38_L (by decide +kernel)
theorem m999_S8 : SliceN false m999_R m999_T (dbl 0xff000000ff00,4,[0, 1, 2, 5]) := mkSlice (w:=8) m999_B m35_B m35_L (by decide +kernel)
def m999_Z : List SliceD := [(dbl 0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]),(dbl 0xff00ff00ff00ff,7,[0, 1, 2, 4, 5]),(dbl 0xffff0000ffff,7,[0, 1, 2, 3, 5]),(dbl 0xffffffff,8,[0, 1, 2, 3, 4]),(dbl 0xffff0000,5,[0, 1, 2, 3]),(dbl 0x2222222222222222,4,[2, 3, 4, 5]),(dbl 0xff0000,4,[0, 1, 2]),(dbl 0xffff000000000000,5,[0, 1, 2, 3]),(dbl 0xff000000ff00,4,[0, 1, 2, 5])]
theorem m999_Y : ∀ s ∈ m999_Z, SliceN false m999_R m999_T s := by
  unfold m999_Z
  simp only [List.forall_mem_cons]
  exact ⟨m999_S0,m999_S1,m999_S2,m999_S3,m999_S4,m999_S5,m999_S6,m999_S7,m999_S8,by simp⟩
def m999_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(4,[]),(3,[(0,0,1)]),(5,[]),(2,[(0,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(0,[(1,0,2)]),(6,[]),(3,[(1,0,3)]),(0,[(1,1,2)]),(2,[(1,1,3)]),(3,[(1,1,3)]),(0,[(1,0,3)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(1,3,4)]),(0,[(0,0,1),(1,4,5)]),(7,[]),(0,[(0,0,1),(1,3,4)]),(0,[(0,0,1),(1,3,5)]),(0,[(0,0,1),(1,2,5)]),(2,[(1,1,3),(0,0,5)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(0,1,5)]),(3,[(1,0,1),(0,2,5)]),(2,[(1,0,1),(0,2,5)]),(3,[(1,0,1),(0,4,5)]),(8,[]),(1,[(0,0,1),(1,4,5)]),(0,[(1,1,3),(1,3,4)]),(0,[(1,2,3),(1,3,4)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,2,3),(1,3,4)])]
def m999_t : Tabs := (m999_C.map (mkCut false m999_Z),[(41,58),(38,60),(41,49),(25,9),(14,6),(3,1),(22,6),(41,9),(14,10),(21,17),(21,37),(38,6),(14,13),(3,49),(38,34),(21,20),(38,37),(3,2),(3,26),(14,28),(14,58),(21,60),(22,26),(41,44),(25,49),(3,50),(22,58),(41,37),(38,58),(25,13),(3,6),(3,58),(3,13),(21,49),(21,13),(41,13),(3,37),(25,60)],[(21,26,17,14,20,25),(25,6,9,22,26,3),(14,17,6,25,10,21),(14,17,10,21,13,3),(22,9,6,25,28,3),(38,9,6,41,36,3),(14,17,6,25,13,3)],[[]])
theorem m999_W : TabsP false m999_R m999_T m999_t := ⟨cutsGood m999_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def m999_D9 : List StD := [
ey ([w0,w1,w2,w3,w4,w5],[10000,10001,10002,0,10003,3,10004,30000,10005,10006,10007,1,2,10008,10009,10010,10011],[387,24585,2245,4753,66593,24842,2246,4754,66850,24652,25112,74760,2708,66660,33952])]
set_option maxHeartbeats 0 in
noncomputable def m999_D8 : List StD := [
ey ([w18,w0,w1,w2,w3,w4,w5],[10000,10001,4,10002,20000,7,10004,10008,30000,10006,8,5,10003,10007,10009,10010,10011,10012,9,0,1,2,3,6],[0,0,132,2328,8651536,8480,132097,16517,3145,266769,73761,16518,90,4626,204818,16588,21124,73860,4632,73816,41232]),
ey ([w0,w1,w23,w2,w3,w4,w5],[10000,10002,10013,10,8,10004,13,10006,10008,10011,10012,30000,11,12,10003,10007,10010,0,1,2,3,20001,20002,20003,6],[4195329,0,265,8392739,4210817,33345,0,2098452,2098214,4210820,2130436,2312,2361346,21497984,576,2101538,16776,33544,8405122,2130466,4262400]),
ey ([w0,w1,w2,w3,w27,w4,w5],[10001,10000,20003,10014,14,1,10002,10006,16,8,10005,10010,30000,15,10007,10011,0,2,6],[1539,26,32,0,2182,49414,1561,4193,4609,10373,50433,24,24,152,49416,0,228,49252,141444,49408,22532]),
ey ([w0,w1,w2,w3,w28,w4,w5],[10000,10003,20001,10009,10011,17,15,10006,1,19,10007,10010,10012,10015,30000,10008,18,20000,20004,0,2,3],[135173,303113,24833,286721,196739,271377,36908,256,0,135362,5652,32808,32808,32938,1084,0,16770,1552,198722,528,149520]),
ey ([w0,w1,w2,w3,w4,w68,w5],[15,10000,10004,10016,10002,20,10008,10011,8,2,10005,10007,10010,30000],[266,98,23,514,0,2179,1384,29,4105,8201,3209,85,4192,96,2241,4113,21,2197,0,4225,2177]),
ey ([w0,w1,w2,w3,w4,w69,w5],[15,10000,10002,10011,21,10004,10007,10013,2,10001,10008,10009,30000,20002],[8834,3090,39,259,4099,75,3728,549,384,0,8392,3109,3088,5137,1097,5,5,109,0,4105,73]),
ey ([w0,w1,w2,w3,w4,w139,w5],[15,10000,10013,10007,10011,22,10012,10014,2,30000,10002,10009,10017,20000,20003],[24642,2210,5123,259,4611,20506,2276,9796,261,517,8220,160,2208,2208,2201,1025,0,1049,0,521,25]),
ey ([w0,w1,w2,w3,w4,w140],[10018,10019,10002,10004,10007,23,15,10011,2,30000,10005,10008,10009,10010,10015],[17923,22561,589,8449,721,7202,1614,8962,722,6188,14368,6320,8772,220])]
set_option maxHeartbeats 0 in
noncomputable def m999_D7 : List StD := [
ey ([w18,w0,w1,w2,w3,w4,w141],[20000,10004,10014,8,10006,24,10007,10015,10016,10003,10010,30000,25],[0,0,36,2051,4113,0,257,164,138,657,193,268,259,785,321,38,533,101,531,67,1089]),
ey ([w18,w0,w1,w2,w3,w4,w140],[20000,10002,10011,10008,10012,10015,10009,26,9,10004,10019,6,23,30000],[0,0,136,8195,2305,2053,17,232,547,289,37,216,531,1025,1029,586,200,204,3,519]),
ey ([w18,w0,w1,w2,w3,w85,w5],[20000,10004,10014,8,10006,27,10007,10015,10016,10003,10010,30000,25],[0,0,36,2051,0,4161,257,164,138,657,193,268,259,785,321,38,533,101,531,67,1089]),
ey ([w18,w0,w1,w2,w56,w4,w5],[20000,10004,10014,8,10006,28,10007,10015,10016,10003,10010,30000],[0,0,36,0,2065,2113,257,164,138,657,193,268,259,785,321,38,533,101,531,67,1089]),
ey ([w46,w0,w1,w2,w3,w4,w5],[20004,10001,10020,10021,10006,10007,10009,20005,10011,15,10003,10010,10012,28,29,2,20001],[0,77824,8197,8705,1168,289,69640,77,9,1176,296,71,3,1042,4386,69,1044,292,1168,289,2208]),
ey ([w88,w0,w1,w2,w3,w4,w5],[20003,10022,10004,10013,10002,10023,9,25,10011,10012,10009,0,30000,20001],[0,584,11266,17,193,385,545,1058,53,161,289,1546,540,137,265,22,194,259,17,277,4353]),
ey ([w142,w0,w1,w2,w3,w4,w5],[20003,10012,10020,10006,10024,10009,10011,20004,10025,10003,10004,10007,30000,20000],[0,3,164,1041,521,2113,8450,420,1297,776,2368,166,1043,523,2115,1076,524,2116,1560,2128,4169]),
ey ([w143,w0,w1,w2,w3,w4,w140],[20003,10013,10008,10004,10024,10018,30,10012,20002,10010,23,20005,2],[0,258,68,25,4609,0,416,100,56,545,33,390,154,770,258,29,580,68,537,25]),
ey ([w0,w144,w1,w2,w3,w4,w5],[8,10018,10026,20000,10001,10003,10027,10011,10010,28,25],[515,19,7,67,35,131,0,517,584,1064,1160,21,88,56,145,68,300,140,360,200,392]),
ey ([w0,w94,w1,w2,w3,w4,w5],[20002,10000,10004,15,10003,8,10012,25,10010,0,30000],[3,66,34,15,19,11,0,545,1037,25,137,96,76,89,193,12,280,137,277,133,257]),
ey ([w0,w145,w1,w2,w3,w4,w5],[20005,10018,10008,25,10001,10010,8,10024,10011,2],[3,82,71,131,35,266,0,69,641,41,264,84,208,56,336,133,37,269,161,385,289]),
ey ([w0,w146,w1,w2,w3,w4,w140],[20003,10018,10004,10008,10012,10009,6,31,10024,10010,10015,23,30000],[3,1042,1066,262,515,3,0,136,4101,577,0,184,277,592,64,300,680,168,773,261]),
ey ([w0,w1,w48,w23,w3,w4,w5],[20003,10028,10027,10012,10025,10013,10029,10011,10009,32,10000,10004,10006,10010,10030,30000],[1032,16642,0,3092,4176,145,298,0,2092,4192,161,0,6,66,387,32773,32833,641,4165,2181,8321]),
ey ([w0,w1,w48,w3,w4,w5],[10031,10026,10013,10004,10029,10011,10012,10024,20001,10010,20003,10006,10007,10030,8,33,10023,30000,20002,20006],[327745,548866,1161,3089,5153,16710,460,264212,4388,394,557074,4386,1688,4512,132640]),
ey ([w0,w1,w49,w23,w2,w4,w5],[20006,10026,10031,10032,10004,10006,10003,10011,10009,10012,10024,10000,10007,10010,30000,15],[2560,1044,0,263,100,4228,1048,0,266,105,4233,0,1042,1136,5248,16387,16417,32897,99,4226,8321]),
ey ([w0,w1,w97,w23,w2,w3,w5],[20001,10026,10024,10000,10004,10013,12,10007,10009,10010,10003,10012,34,30000],[2056,584,0,267,29,4233,545,0,2338,2100,161,0,1602,1556,704,8195,8197,4225,22,131,133]),
ey ([w0,w1,w23,w2,w3,w4,w140],[20003,10020,10032,10018,10004,10024,20006,10013,20002,12,10012,10030,30000,15],[1280,0,2051,56,9,9,0,262,52,384,384,4162,8209,8705,12289,51,66,66,49,49]),
ey ([w0,w1,w147,w3,w4,w5],[15,10000,10003,10004,10033,10001,10005,10008,10011,10024,10006,10007,10030,20001,30000,20000,20004],[41058,69776,70154,1031,71938,8432,8744,33828,10592,8856,1173,10512,34316,11008,16645]),
ey ([w0,w1,w2,w3,w56,w4,w5],[20004,10001,10031,10033,20000,10034,10007,10008,10011,10006,10010,10015],[2055,2188,5,2053,548,324,139,3,18,546,323,137,137,169,328,0,48,321,48,321,1104]),
ey ([w0,w1,w2,w3,w27,w4,w140],[20003,10012,20005,10008,10009,10011,15,10002,35,10016,10022,20000,2],[2051,28,65,0,321,97,30,898,2561,67,547,1156,1028,28,60,0,129,161,4161,97]),
ey ([w0,w1,w2,w3,w28,w4,w140],[35,10030,10032,15,10008,10009,10015,10004,10007,10010,10011,10012,30000,20005,20006],[2114,50,131,24642,579,1346,52,12,0,524,1292,184,24624,561,1328,0,4737,1409,520,4361]),
ey ([w0,w1,w2,w3,w148,w4,w5],[20006,10026,10021,10032,10006,10004,10003,10011,10024,10007,10009,10010,10012,30000,2,3],[4101,1031,292,0,85,644,1034,296,0,89,649,290,8195,83,642,0,368,896,16401,32897,2177]),
ey ([w0,w1,w2,w3,w4,w141],[25,10031,10004,24,10013,10008,10011,10012,8,36,10006,10009,10010,20000],[394,2090,774,5123,67,2232,8596,13328,8656,2092,3112,104,1029,69,4161]),
ey ([w0,w1,w2,w3,w85,w5],[15,10000,10003,10004,27,10013,10006,10008,10010,10011,10024,8],[2098,146,1035,71,2563,2224,1065,101,545,1161,197,641,1101,1537,769]),
ey ([w0,w1,w2,w3,w69,w140],[15,10000,10007,10004,10006,37,10013,10027,10008,10009,10019,30000,20002],[5186,802,139,2051,23,1888,1225,0,4180,897,2337,789,137,157,21]),
ey ([w0,w1,w2,w3,w139,w140],[15,10032,10018,10034,38,10008,10011,10012,10009,10010,10014,10015,10024,30000,20005,20000,20003],[100484,18724,4101,25092,65612,306,45058,515,75,4400,1584,312,0,4105,585]),
ey ([w0,w1,w2,w56,w4,w5],[10031,10001,10004,10007,28,10014,20000,10034,10011,10032,10006,10010,10024,8,10008,10015,20005,30000],[41475,32817,102405,66689,8521,8752,4166,1218,842,86052,176,16696,4292,4424,133192]),
ey ([w0,w1,w2,w27,w28,w4,w5],[35,10026,10001,10024,8,10010,10018,10004,10035,10021,20001,28],[596,594,0,536,97,784,22,148,0,52,276,1154,11,35,258,2185,161,385,41,265,289]),
ey ([w0,w1,w2,w28,w4,w139,w5],[20000,10025,10009,10001,10024,10007,39,10004,10014,10015,18,10032,20005,30000],[2570,774,4626,1027,131,35,2308,0,9,137,2089,4372,324,452,356,1041,1169,49,0,8225,161])]
set_option maxHeartbeats 0 in
noncomputable def m999_D6 : List StD := [
ey ([w88,w0,w1,w2,w3,w140],[10012,10008,15,10009,10006,10024,10023,10004,10007,10010,10013,10000,2,20001],[0,5633,8714,676,532,2049,74,228,340,1035,1185,1296,170,282,432]),
ey ([w142,w0,w1,w2,w3,w140],[10032,10020,10004,20002,10034,10024,10030,10010,10019,20001,10003,10006,10009,10018],[0,137,4738,676,2200,329,4162,8228,10256,4099,37,2320,4134,1042,52]),
ey ([w0,w1,w48,w49,w4,w5],[10028,10032,10031,20002,10004,10034,10035,10013,10030,10003,10010,10012,10024],[2060,265,4116,44,76,11,4114,168,200,4113,545,73,4144,4168,1096]),
ey ([w0,w1,w48,w97,w3,w5],[10026,10031,10032,10024,10011,10007,10010,33,10004,10009,10016,10006,10023,10030,10034],[5122,8705,2114,266,50,517,2244,268,1076,193,265,49,16648,208,56]),
ey ([w0,w1,w48,w3,w4,w140],[10020,10032,10018,20002,10024,33,10004,20003,10013,10030,10035,10010,10012],[4108,521,84,2060,1036,11,82,2312,1288,209,2081,1025,2256,1232]),
ey ([w0,w1,w49,w97,w2,w5],[10028,10032,10031,20002,10004,10034,10035,10013,10030,10003,10010,10012,10024],[2060,4116,44,265,76,4114,168,11,200,4144,4113,4168,545,1096,73]),
ey ([w0,w1,w149,w2,w3,w4],[10032,10020,20002,10018,10004,10024,20003,20006,10013,10010,10011,10012,10030],[2060,1036,4102,56,524,1284,7,49,772,1154,1136,1540,114,642,624]),
ey ([w0,w1,w150,w3,w4,w5],[10036,10037,10033,35,10004,10010,10035,10024,10008,10011,10019,10006,10017],[5123,262,4242,6178,578,261,1169,3104,577,404,300,68,184,704,104]),
ey ([w0,w1,w147,w3,w140],[15,10030,10019,10003,10004,10005,10008,10009,10021,10006,10024,20001,20000,20004],[6438,8386,9488,779,2276,3124,4620,3280,713,5656]),
ey ([w0,w1,w2,w3,w151,w4],[10030,15,10020,10021,10032,10035,35,10009,10034,10011,10012],[1033,133,74,552,329,148,82,562,274,198,36,324,610,258,290]),
ey ([w0,w1,w2,w56,w4,w141],[10026,8,20000,10004,10003,10016,10015,10024,10031,10010,10011,10019],[352,323,456,274,1346,35,2216,2068,3108,137,533,1029,664,1156,1540]),
ey ([w0,w1,w2,w56,w4,w140],[10032,10037,35,10009,20000,10004,10011,10024,10008,10007,10019],[1043,266,166,22,594,265,177,1040,1600,424,284,840,176,736]),
ey ([w0,w1,w2,w56,w85,w5],[10026,8,20000,10004,10003,10016,10006,10018,10024,10010,10011,10015],[2208,2179,2440,212,1154,35,300,116,1058,265,85,1029,344,1284,1540]),
ey ([w0,w1,w2,w128,w4,w5],[10028,10021,20002,10032,10004,10034,10001,10035,10018,10003,10010,10024],[330,263,2066,292,134,13,2128,100,204,2065,545,133,2096,2180,1156]),
ey ([w0,w1,w2,w152,w4,w140],[10036,10020,10015,35,20002,10004,10024,10017,10035,10010,10013],[149,150,108,660,404,19,105,1552,273,106,522,258,616,360]),
ey ([w0,w1,w2,w28,w139,w140],[10017,15,10034,10009,10010,10015,40,10004,10008,10012,20005,10011,10014,10024],[545,297,9249,177,2085,840,0,1680,2566,9480,4184,332,9360,8198,2196])]
def m999_D5 : List StD := []
theorem m999_I5 : LevelN false m999_T 5 m999_D5 := by intro s h; cases h
noncomputable def m999_q6 (i : Nat) : Bool := levelOK false m999_T m999_t 5 (m999_D5.map Prod.fst) ((m999_D6.drop (i*16)).take 16)
theorem m999_C6x0 : m999_q6 0 = true := by decide +kernel
theorem m999_I6 : LevelN false m999_T 6 m999_D6 := levelStep m999_B m999_W m999_I5 (chunks 16 m999_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m999_C6x0
  ))
noncomputable def m999_q7 (i : Nat) : Bool := levelOK false m999_T m999_t 6 (m999_D6.map Prod.fst) ((m999_D7.drop (i*16)).take 16)
theorem m999_C7x0 : m999_q7 0 = true := by decide +kernel
theorem m999_C7x1 : m999_q7 1 = true := by decide +kernel
theorem m999_I7 : LevelN false m999_T 7 m999_D7 := levelStep m999_B m999_W m999_I6 (chunks 16 m999_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m999_C7x0
  · exact m999_C7x1
  ))
noncomputable def m999_q8 (i : Nat) : Bool := levelOK false m999_T m999_t 7 (m999_D7.map Prod.fst) ((m999_D8.drop (i*16)).take 16)
theorem m999_C8x0 : m999_q8 0 = true := by decide +kernel
theorem m999_I8 : LevelN false m999_T 8 m999_D8 := levelStep m999_B m999_W m999_I7 (chunks 16 m999_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m999_C8x0
  ))
noncomputable def m999_q9 (i : Nat) : Bool := levelOK false m999_T m999_t 8 (m999_D8.map Prod.fst) ((m999_D9.drop (i*16)).take 16)
theorem m999_C9x0 : m999_q9 0 = true := by decide +kernel
theorem m999_I9 : LevelN false m999_T 9 m999_D9 := levelStep m999_B m999_W m999_I8 (chunks 16 m999_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact m999_C9x0
  ))
theorem m999_L : LowN false m999_R m999_T 10 := lowSearch m999_B m999_I9 (by decide +kernel)

def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => Nat.testBit (3941133000 * 2 ^ 32 + 3941124232) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0))
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W s999_T
theorem graph_proper : proper graph := (baseOK_ok s999_B).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok s999_B
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W s999_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] s999_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 9) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 9 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=10) m999_L k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
        simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=9) s999_L k (by omega) run

def tableWitness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [12, 14]⟩], 15⟩

theorem witnessMono : PEqualNP.MetaComplexity.Monotone2 tableWitness := by
  simp [PEqualNP.MetaComplexity.Monotone2, tableWitness]

theorem witnessSize : tableWitness.size ≤ 10 := by decide

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, tableWitness.eval (List.ofFn x) = target x := by
  unfold target
  decide +kernel

end PEqualNP.Outside.L_meta_83805

theorem PEqualNP.Outside.L_meta_83805 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941133000 * 2 ^ 32 + 3941124232) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941133000 * 2 ^ 32 + 3941124232) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  by_cases hs : s < 10
  · exfalso
    obtain ⟨C, legal, size, eval⟩ := h
    have size' : C.gates.length ≤ s := size
    exact PEqualNP.Outside.L_meta_83805.tooSmall ⟨C, legal, (by omega : C.gates.length ≤ 9), eval⟩
  · exact ⟨PEqualNP.Outside.L_meta_83805.tableWitness, PEqualNP.Outside.L_meta_83805.witnessMono, (by have := PEqualNP.Outside.L_meta_83805.witnessSize; omega), PEqualNP.Outside.L_meta_83805.witnessEval⟩
