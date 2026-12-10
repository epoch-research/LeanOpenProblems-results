import Submission.Erdos713.PPath

/-! # Simultaneously selecting paths with disjoint cores and disjoint mark sets -/

namespace E713.PPath

open Finset Fintype
open scoped Classical

/-- Unnormalised weight of an event. -/
noncomputable def evMass {X : Type*} [Fintype X] (μ : X → ℝ) (P : X → Prop) : ℝ :=
  ∑ x, if P x then μ x else 0

lemma exists_avoiding {X I : Type*} [Fintype X] [Fintype I]
    (μ : X → ℝ) (bad : I → X → Prop) (cap : I → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hbound : ∀ i, evMass μ (bad i) ≤ cap i)
    (hroom : (∑ i, cap i) < ∑ x, μ x) : ∃ x, 0 < μ x ∧ ∀ i, ¬ bad i x := by
  classical
  by_contra! hx
  have hle (x) : μ x ≤ ∑ i, (if bad i x then μ x else 0) := by
    by_cases hp : 0 < μ x
    · obtain ⟨i,hi⟩ := hx x hp
      have h := single_le_sum (f:=fun i ↦ if bad i x then μ x else 0)
        (fun i (_ : i ∈ (univ : Finset I)) ↦ by split_ifs <;> first | exact hμ _ | rfl) (mem_univ i)
      simpa only [if_pos hi] using h
    · simp [le_antisymm (le_of_not_gt hp) (hμ x)]
  have h := sum_le_sum (s:=univ) (fun x _ ↦ hle x)
  rw [sum_comm] at h
  have hle' : (∑ x, μ x) ≤ ∑ i, evMass μ (bad i) := h
  exact (hle'.trans (sum_le_sum (fun i _ ↦ hbound i))).not_gt hroom

variable {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]

/-- A routed record for every incidence, with both ledgers separated.  Marks need not avoid
other cores, since only a bounded number of vertices will ultimately be charged to that loss. -/
structure Selected {F : Pattern} {k : ℕ} (roles : F.Role → V) (marks : V → V → Finset W)
    (near : W → Finset V) (μ : F.IEdge → Trace k V → ℝ) (r : F.IEdge → Trace k V) : Prop where
  pos : ∀ e, 0 < μ e (r e)
  roles_free : ∀ e z, roles z ∉ coreSet (r e)
  core_sep : ∀ e f, e ≠ f → Disjoint (coreSet (r e)) (coreSet (r f))
  mark_sep : ∀ e f, e ≠ f → Disjoint (markSet marks (r e)) (markSet marks (r f))
  light : ∀ e x w, w ∈ markSet marks (r e) → roles x ∉ near w

/-- Given lower chain mass at fixed endpoints and upper bounds for each old vertex and
unrelated-role event, route all incidences greedily. These estimates remain valid against
any previously chosen (even adversarial) records thanks to the lightness invariant. -/
theorem choose_traces {F : Pattern} {k : ℕ} (roles : F.Role → V) (marks : V → V → Finset W)
    (near : W → Finset V) (μ : F.IEdge → Trace k V → ℝ) (γ c m θ : ℝ) (u v : ℕ)
    (hμ : ∀ e r, 0 ≤ μ e r) (htot : ∀ e, γ ≤ ∑ r, μ e r)
    (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hcc : ∀ e r, 0 < μ e r → (coreSet r).card ≤ u)
    (hmc : ∀ e r, 0 < μ e r → (markSet marks r).card ≤ v)
    (hC : ∀ e x, evMass (μ e) (fun r ↦ x ∈ coreSet r) ≤ c)
    (hM : ∀ e w, roles (.inl (F.left e)) ∉ near w → roles (.inr (F.right e)) ∉ near w →
      evMass (μ e) (fun r ↦ w ∈ markSet marks r) ≤ m)
    (hE : ∀ e z, evMass (μ e) (fun r ↦ ∃ w ∈ markSet marks r, roles z ∈ near w) ≤ θ)
    (hroom : ((Fintype.card F.Role : ℝ) + F.edgeCount*u)*c + F.edgeCount*v*m +
      (Fintype.card F.Role : ℝ)*θ < γ) :
    ∃ r, Selected roles marks near μ r := by
  classical
  have go (s : Finset F.IEdge) : ∃ r : F.IEdge → Trace k V,
      (∀ e ∈ s, 0 < μ e (r e)) ∧ (∀ e ∈ s, ∀ z, roles z ∉ coreSet (r e)) ∧
      (∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint (coreSet (r e)) (coreSet (r f))) ∧
      (∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint (markSet marks (r e)) (markSet marks (r f))) ∧
      (∀ e ∈ s, ∀ z w, w ∈ markSet marks (r e) → roles z ∉ near w) := by
    induction s using Finset.induction with
    | empty => exact ⟨Classical.arbitrary _, by simp⟩
    | insert e s hes ih =>
      obtain ⟨r,hp,hr,hsC,hsM,hl⟩ := ih
      let C := univ.image roles ∪ s.biUnion (fun f ↦ coreSet (r f))
      let M := s.biUnion (fun f ↦ markSet marks (r f))
      have hsu : s.card ≤ F.edgeCount := by simpa [Pattern.IEdge] using card_le_univ s
      have hcC : C.card ≤ Fintype.card F.Role + F.edgeCount*u :=
        (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans_eq card_univ)
          ((card_biUnion_le_card_mul s _ u fun f hf ↦ hcc f _ (hp f hf)).trans
            (Nat.mul_le_mul_right u hsu)))
      have hcM : M.card ≤ F.edgeCount*v :=
        (card_biUnion_le_card_mul s _ v fun f hf ↦ hmc f _ (hp f hf)).trans
          (Nat.mul_le_mul_right v hsu)
      have light {w} (hw : w ∈ M) (z : F.Role) : roles z ∉ near w := by
        obtain ⟨f,hf,hwf⟩ := mem_biUnion.mp hw; exact hl f hf z w hwf
      let I := C ⊕ M ⊕ F.Role
      let bad : I → Trace k V → Prop :=
        Sum.elim (fun x r ↦ (x : V) ∈ coreSet r) (Sum.elim
          (fun w r ↦ (w : W) ∈ markSet marks r)
          (fun z r ↦ ∃ w ∈ markSet marks r, roles z ∈ near w))
      let cap : I → ℝ := Sum.elim (fun _ ↦ c) (Sum.elim (fun _ ↦ m) (fun _ ↦ θ))
      have hB (j : I) : evMass (μ e) (bad j) ≤ cap j := by
        rcases j with x | w | z
        · exact hC e x
        · exact hM e w (light w.prop _) (light w.prop _)
        · exact hE e z
      have hsum : (∑ j, cap j) < ∑ r, μ e r := by
        have a : (C.card : ℝ) ≤ (Fintype.card F.Role : ℝ) + F.edgeCount*u := by exact_mod_cast hcC
        have b : (M.card : ℝ) ≤ (F.edgeCount : ℝ)*v := by exact_mod_cast hcM
        simpa [I,cap,Fintype.sum_sum_type,add_assoc] using
          (by linarith [mul_le_mul_of_nonneg_right a hc, mul_le_mul_of_nonneg_right b hm, htot e] :
            (C.card : ℝ)*c + ((M.card : ℝ)*m + (Fintype.card F.Role : ℝ)*θ) < ∑ r, μ e r)
      obtain ⟨q,hq,hfresh⟩ := exists_avoiding (μ e) bad cap (hμ e) hB hsum
      have hfC {x} (hx : x ∈ C) : x ∉ coreSet q := hfresh (.inl ⟨_,hx⟩)
      have hfM {w} (hw : w ∈ M) : w ∉ markSet marks q := hfresh (.inr (.inl ⟨_,hw⟩))
      have hqC {f} (hf : f ∈ s) : Disjoint (coreSet q) (coreSet (r f)) :=
        disjoint_right.mpr fun _ hx ↦ hfC (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,hx⟩))
      have hqM {f} (hf : f ∈ s) : Disjoint (markSet marks q) (markSet marks (r f)) :=
        disjoint_right.mpr fun _ hx ↦ hfM (mem_biUnion.mpr ⟨f,hf,hx⟩)
      let r' := Function.update r e q
      have hnew : r' e = q := Function.update_self ..
      have hold {f} (hf : f ∈ s) : r' f = r f := Function.update_of_ne (ne_of_mem_of_not_mem hf hes) ..
      refine ⟨r',?_,?_,?_,?_,?_⟩
      · intro f hf; rcases mem_insert.mp hf with rfl|hf
        · rwa [hnew]
        · rw [hold hf]; exact hp _ hf
      · intro f hf z; rcases mem_insert.mp hf with rfl|hf
        · rw [hnew]; exact hfC (mem_union_left _ (mem_image.mpr ⟨z,mem_univ _,rfl⟩))
        · rw [hold hf]; exact hr _ hf z
      · intro f hf g hg h
        rcases mem_insert.mp hf with rfl|hf <;> rcases mem_insert.mp hg with rfl|hg
        · exact (h rfl).elim
        · rw [hnew,hold hg]; exact hqC hg
        · have hh : f ∈ s := (mem_insert.mp hf).resolve_left h
          rw [hnew,hold hh]; exact (hqC hh).symm
        · rw [hold hf,hold hg]; exact hsC _ hf _ hg h
      · intro f hf g hg h
        rcases mem_insert.mp hf with rfl|hf <;> rcases mem_insert.mp hg with rfl|hg
        · exact (h rfl).elim
        · rw [hnew,hold hg]; exact hqM hg
        · have hh : f ∈ s := (mem_insert.mp hf).resolve_left h
          rw [hnew,hold hh]; exact (hqM hh).symm
        · rw [hold hf,hold hg]; exact hsM _ hf _ hg h
      · intro f hf z w hw hzw; rcases mem_insert.mp hf with rfl|hf
        · rw [hnew] at hw; exact hfresh (.inr (.inr z)) ⟨w,hw,hzw⟩
        · rw [hold hf] at hw; exact hl _ hf z w hw hzw
  obtain ⟨r,hp,hr,hc,hm,hl⟩ := go univ
  exact ⟨r,⟨fun e ↦ hp e (mem_univ _), fun e ↦ hr e (mem_univ _),
    fun e f ↦ hc e (mem_univ _) f (mem_univ _),fun e f ↦ hm e (mem_univ _) f (mem_univ _),
    fun e ↦ hl e (mem_univ _)⟩⟩

end E713.PPath
