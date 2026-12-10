import Submission.Tree.Basic

/-!
# From integer-weighted trees to finite sets of natural numbers

An injective Boolean subset-sum map on the tree together with one extra weight
produces a finite set of positive natural numbers with distinct subset sums.
The finite indexing and the transport to natural-number finsets are internal to
this module and use only `Submission.Tree.Basic`.
-/

namespace ErdosTree

namespace FiniteSetBridge

/-- One index for each vertex, in root/left/right order. -/
def Index : ℕ → Type
  | 0 => Unit
  | h + 1 => Unit ⊕ (Index h ⊕ Index h)

instance indexDecidableEq (h : ℕ) : DecidableEq (Index h) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Unit ⊕ (Index h ⊕ Index h)))

instance indexFintype (h : ℕ) : Fintype (Index h) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ (Index h ⊕ Index h)))

theorem card_index (h : ℕ) : Fintype.card (Index h) = nodes h := by
  induction h with
  | zero => exact Fintype.card_unit
  | succ h ih =>
    change Fintype.card (Unit ⊕ (Index h ⊕ Index h)) = _
    simp only [Fintype.card_sum, Fintype.card_unit, ih, nodes_succ]
    omega

/-- Read the weight at a vertex. -/
def lookup {α : Type} : {h : ℕ} → Tree h α → Index h → α
  | 0, w, _ => w
  | _ + 1, w, Sum.inl _ => w.1
  | _ + 1, w, Sum.inr (Sum.inl i) => lookup w.2.1 i
  | _ + 1, w, Sum.inr (Sum.inr i) => lookup w.2.2 i

/-- Assemble a tree from its values at the vertices. -/
def tabulate {α : Type} : {h : ℕ} → (Index h → α) → Tree h α
  | 0, f => f ()
  | _ + 1, f =>
    (f (Sum.inl ()), tabulate (fun i => f (Sum.inr (Sum.inl i))),
      tabulate (fun i => f (Sum.inr (Sum.inr i))))

@[simp] theorem lookup_tabulate {α : Type} {h : ℕ} (f : Index h → α) (i : Index h) :
    lookup (tabulate f) i = f i := by
  induction h with
  | zero => cases i; rfl
  | succ h ih =>
    cases i with
    | inl u => cases u; rfl
    | inr i => cases i <;> simp only [lookup, tabulate, ih]

theorem tabulate_injective {α : Type} {h : ℕ} :
    Function.Injective (tabulate (α := α) (h := h)) := by
  intro f g hfg
  funext i
  simpa only [lookup_tabulate] using congrArg (fun t : Tree h α => lookup t i) hfg

theorem all_lookup {α : Type} {h : ℕ} {p : α → Prop} {w : Tree h α}
    (hw : Tree.All p w) (i : Index h) : p (lookup w i) := by
  induction h with
  | zero => exact hw
  | succ h ih =>
    cases i with
    | inl u => exact hw.1
    | inr i =>
      cases i with
      | inl i => exact ih hw.2.1 i
      | inr i => exact ih hw.2.2 i

theorem sum_tabulate {h : ℕ} (w : Tree h ℤ) (f : Index h → Bool) :
    Tree.sum w (tabulate f) = ∑ i, if f i then lookup w i else 0 := by
  induction h with
  | zero =>
    change (if f () then w else 0) = ∑ i : Unit, if f i then w else 0
    simp only [Fintype.sum_unique]
  | succ h ih =>
    change (if f (Sum.inl ()) then w.1 else 0) +
        Tree.sum w.2.1 (tabulate (fun i => f (Sum.inr (Sum.inl i)))) +
        Tree.sum w.2.2 (tabulate (fun i => f (Sum.inr (Sum.inr i)))) =
      ∑ i : Unit ⊕ (Index h ⊕ Index h), if f i then lookup w i else 0
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, lookup, ih]
    exact add_assoc _ _ _

/-- The extra index `none` represents the additional maximum weight. -/
def weight {h : ℕ} (w : Tree h ℤ) (N : ℕ) : Option (Index h) → ℤ
  | none => N
  | some i => lookup w i

/-- Encode a Boolean assignment on all indices as an extra bit and a tree. -/
def encode {h : ℕ} (f : Option (Index h) → Bool) : Bool × Tree h Bool :=
  (f none, tabulate (fun i => f (some i)))

theorem encode_injective {h : ℕ} : Function.Injective (encode (h := h)) := by
  intro f g hfg
  have hnone : f none = g none := congrArg Prod.fst hfg
  have hsome : (fun i => f (some i)) = (fun i => g (some i)) :=
    tabulate_injective (congrArg Prod.snd hfg)
  funext i
  cases i with
  | none => exact hnone
  | some i => exact congrFun hsome i

theorem sum_encode {h : ℕ} (w : Tree h ℤ) (N : ℕ)
    (f : Option (Index h) → Bool) :
    (if (encode f).1 then (N : ℤ) else 0) + Tree.sum w (encode f).2 =
      ∑ i, if f i then weight w N i else 0 := by
  simp only [encode, sum_tabulate, Fintype.sum_option, weight]
  rfl

/-- Boolean-mask injectivity implies injectivity of sums over indexed finsets. -/
theorem indexed_sum_injective {h : ℕ} (w : Tree h ℤ) (N : ℕ)
    (hinj : Function.Injective (fun p : Bool × Tree h Bool =>
      (if p.1 then (N : ℤ) else 0) + Tree.sum w p.2)) :
    Function.Injective (fun s : Finset (Option (Index h)) => s.sum (weight w N)) := by
  intro s t hst
  have he : encode (fun i => decide (i ∈ s)) = encode (fun i => decide (i ∈ t)) := by
    apply hinj
    have hs := sum_encode w N (fun i => decide (i ∈ s))
    have ht := sum_encode w N (fun i => decide (i ∈ t))
    simp only [decide_eq_true_eq, Fintype.sum_ite_mem] at hs ht
    exact hs.trans (hst.trans ht.symm)
  have hf := encode_injective he
  ext i
  exact decide_eq_decide.mp (congrFun hf i)

/-- Transport positive integer indexed weights to a natural-number finset.
Singleton subsets ensure that distinct indices have distinct weights. -/
theorem exists_finset_of_indexed {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ℤ) {N : ℕ} (hb : ∀ i, 0 < v i ∧ v i ≤ (N : ℤ))
    (hinj : Function.Injective (fun s : Finset ι => s.sum v)) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι ∧ A ⊆ Finset.Icc 1 N ∧
      Function.Injective (fun s : {S : Finset ℕ // S ∈ A.powerset} => s.val.sum id) := by
  classical
  let u : ι → ℕ := fun i => (v i).toNat
  have hu (i : ι) : (u i : ℤ) = v i := Int.toNat_of_nonneg (hb i).1.le
  have hsum : Function.Injective (fun s : Finset ι => s.sum u) := by
    intro s t hst
    apply hinj
    have he := congrArg (fun n : ℕ => (n : ℤ)) hst
    simpa only [Nat.cast_sum, hu] using he
  have huinj : Function.Injective u := by
    intro i j hij
    have he : ({i} : Finset ι) = {j} := hsum (by simpa only [Finset.sum_singleton] using hij)
    simpa only [Finset.singleton_inj] using he
  refine ⟨Finset.univ.image u, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ huinj, Finset.card_univ]
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_Icc.mpr
    have hi := hb i
    have hc := hu i
    omega
  · intro s t hst
    obtain ⟨s', hs'⟩ :=
      Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp s.property)
    obtain ⟨t', ht'⟩ :=
      Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp t.property)
    have hsumimage (a : Finset ι) : (a.image u).sum id = a.sum u :=
      Finset.sum_image huinj.injOn
    have he : s'.sum u = t'.sum u := by
      rw [← hsumimage s', ← hsumimage t', hs', ht']
      exact hst
    apply Subtype.ext
    rw [← hs', ← ht', hsum he]

end FiniteSetBridge

/-- A bounded positive integer-weighted tree with an injective subset-sum map,
including the additional weight `N`, gives a natural-number finset of the
expected size with distinct subset sums. -/
theorem exists_finset_of_tree {h N : ℕ} (w : Tree h ℤ) (hN : 0 < N)
    (hb : Tree.All (fun z => 0 < z ∧ z ≤ (N : ℤ)) w)
    (hinj : Function.Injective (fun p : Bool × Tree h Bool =>
      (if p.1 then (N : ℤ) else 0) + Tree.sum w p.2)) :
    ∃ A : Finset ℕ, A.card = nodes h + 1 ∧ A ⊆ Finset.Icc 1 N ∧
      Function.Injective (fun s : {S : Finset ℕ // S ∈ A.powerset} => s.val.sum id) := by
  have hbound : ∀ i : Option (FiniteSetBridge.Index h),
      0 < FiniteSetBridge.weight w N i ∧ FiniteSetBridge.weight w N i ≤ (N : ℤ) := by
    intro i
    cases i with
    | none =>
      change 0 < (N : ℤ) ∧ (N : ℤ) ≤ (N : ℤ)
      exact ⟨by exact_mod_cast hN, le_rfl⟩
    | some i => exact FiniteSetBridge.all_lookup hb i
  obtain ⟨A, hcard, hsub, hsum⟩ := FiniteSetBridge.exists_finset_of_indexed
    (FiniteSetBridge.weight w N) hbound (FiniteSetBridge.indexed_sum_injective w N hinj)
  refine ⟨A, ?_, hsub, hsum⟩
  simpa only [Fintype.card_option, FiniteSetBridge.card_index] using hcard

end ErdosTree
