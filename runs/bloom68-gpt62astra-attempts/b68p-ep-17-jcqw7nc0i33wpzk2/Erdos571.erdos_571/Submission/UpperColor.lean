import Submission.UpperCounts

namespace E571.UpperProof
open Finset
variable {W : Type*} [Fintype W] {m d : ℕ} {G : SimpleGraph W} [DecidableRel G.Adj]

noncomputable def paths (G : SimpleGraph W) (m : ℕ) : Finset (Tuple W m) := by classical exact univ.filter (Valid G)
@[simp] theorem mem_paths {p : Tuple W m} : p ∈ paths G m ↔ Valid G p := by classical simp [paths]

def snoc (p : Tuple W m) (x : W) : Tuple W (m+1) := Fin.lastCases x p
@[simp] theorem snoc_init (p : Tuple W m) (x : W) : init (snoc p x) = p := by ext i; simp [init,snoc]
@[simp] theorem snoc_last (p : Tuple W m) (x : W) : last (snoc p x) = x := by simp [last,snoc]

theorem valid_snoc {p : Tuple W m} (hp : Valid G p) {x : W} (hx : G.Adj (last p) x) (hne : ∀ i, p i ≠ x) : Valid G (snoc p x) := by
  refine ⟨?_,?_⟩
  · intro i j; refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp
    · simp [snoc,Ne.symm (hne _)]
    · simp [snoc,hne _]
    · simpa [snoc] using fun e => congrArg Fin.castSucc (hp.1 (a₁ := i') (a₂ := j') e)
  · intro i; refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa [snoc,last] using hx
    · simpa only [snoc,Fin.succ_castSucc,Fin.lastCases_castSucc] using hp.2 i'

theorem paths_lower (hd : ∀ v, d ≤ G.degree v) (h : ℕ) : Fintype.card W * (d-h)^h ≤ (paths G h).card := by
  classical
  suffices aux : ∀ m ≤ h, Fintype.card W * (d-h)^m ≤ (paths G m).card from aux _ le_rfl
  intro m hm
  induction m with
  | zero =>
    simp only [pow_zero,mul_one]
    calc Fintype.card W = (univ : Finset W).card := by simp
         _ ≤ _ := count_maps (f := fun (x : W) (_ : Fin 1) => x) (by
            intro x _; exact mem_paths.mpr ⟨fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩)
            (fun _ _ _ _ e => congrFun e 0)
  | succ m ih =>
    have hcnt (p : Tuple W m) (hp : p ∈ paths G m) : d-h ≤ ((paths G (m+1)).filter (fun q => init q = p)).card := by
      let n := G.neighborFinset (last p)
      let used := univ.image p
      have hu : used.card ≤ m+1 := card_image_le.trans_eq (by simp)
      have hn : d ≤ n.card := hd _
      calc d-h ≤ n.card - used.card := by omega
           _ ≤ (n \ used).card := le_card_sdiff ..
           _ ≤ _ := count_maps (f := snoc p) (by
              intro x hx; obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
              apply mem_filter.mpr; refine ⟨mem_paths.mpr (valid_snoc (mem_paths.mp hp) ((G.mem_neighborFinset _ _).mp ha) ?_),snoc_init ..⟩
              exact fun i e => hb (mem_image.mpr ⟨i,mem_univ _,e⟩)) (by
                intro _ _ _ _ e; simpa using congrArg last e)
    calc Fintype.card W * (d-h)^(m+1) ≤ (paths G m).card * (d-h) := by
           rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega))
         _ = ∑ _p ∈ paths G m, (d-h) := by simp
         _ ≤ ∑ p ∈ paths G m, ((paths G (m+1)).filter (fun q => init q = p)).card := sum_le_sum hcnt
         _ = _ := (card_eq_sum_card_fiberwise (by
           intro p hp; exact mem_paths.mpr ⟨(mem_paths.mp hp).1.comp (Fin.castSucc_injective _),init_steps (mem_paths.mp hp).2⟩)).symm

/-- A coloring retaining a constant fraction of any specified family of simple paths.
The proof encodes a coloring by its forced version and the color string overwritten. -/
theorem color_family (S : Finset (Tuple W m)) (hs : ∀ p ∈ S, Function.Injective p) :
    ∃ (c : W → Fin (m+1)) (R : Finset (Tuple W m)), R ⊆ S ∧
      (∀ p ∈ R, ∀ i, c (p i) = i) ∧ S.card ≤ R.card * (m+1)^(m+1) := by
  classical
  let C := W → Fin (m+1)
  let force (p : Tuple W m) (c : C) : C := fun v => if h : ∃ i, p i = v then h.choose else c v
  have hf {p : Tuple W m} (hp : p ∈ S) (c : C) (i : Fin (m+1)) : force p c (p i) = i := by
    dsimp [force]; rw [dif_pos ⟨i,rfl⟩]; exact hs p hp ((show ∃ j, p j = p i from ⟨i,rfl⟩).choose_spec)
  let A := S ×ˢ (univ : Finset C)
  let f (a : Tuple W m × C) := force a.1 a.2
  obtain ⟨c,_,hc⟩ := exists_large_fiber (s := A) (t := (univ : Finset C)) (f := f) univ_nonempty (fun _ _ => mem_univ _)
  let B := A.filter (fun a => f a = c)
  have hB : S.card ≤ B.card := by
    simp only [A,card_product,card_univ] at hc
    exact Nat.le_of_mul_le_mul_right (hc.trans_eq (Nat.mul_comm ..)) Fintype.card_pos
  let R := S.filter (fun p => ∀ i, c (p i) = i)
  refine ⟨c,R,filter_subset ..,fun _ hp => (mem_filter.mp hp).2,hB.trans ?_⟩
  let k (a : Tuple W m × C) : Tuple W m × (Fin (m+1) → Fin (m+1)) := (a.1,a.2 ∘ a.1)
  calc B.card ≤ (R ×ˢ (univ : Finset (Fin (m+1) → Fin (m+1)))).card := by
         apply count_maps (f := k)
         · intro u hu; obtain ⟨ha,he⟩ := mem_filter.mp hu
           have hp := (mem_product.mp ha).1
           exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, fun i => (congrFun he _).symm.trans (hf hp u.2 i)⟩,mem_univ _⟩
         · rintro ⟨p,c₁⟩ hu ⟨q,c₂⟩ hv e
           obtain rfl : p = q := congrArg Prod.fst e
           have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
           congr 1; funext v
           by_cases h : ∃ i, p i = v
           · obtain ⟨i,rfl⟩ := h; exact congrFun (congrArg Prod.snd e) i
           · simpa [f, force,h] using congrFun he v
       _ = _ := by simp

end E571.UpperProof
