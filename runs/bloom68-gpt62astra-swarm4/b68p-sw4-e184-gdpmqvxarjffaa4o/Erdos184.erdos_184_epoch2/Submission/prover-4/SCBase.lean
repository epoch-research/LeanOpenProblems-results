import Submission.SCSign
import Submission.SCMatch
import Submission.SCLift
import Submission.SCPack
import Submission.SCGraph

/-! # A polynomial bound in the size of a specified vertex cover -/

namespace EG.SC
variable {V : Type*} [DecidableEq V]

private theorem On.subset_sym2 {U : Finset V} {M : Finset (Sym2 V)} (h : On U M) : M ⊆ U.sym2 := by
  intro p hp
  apply Finset.mem_sym2_iff.mpr
  intro x hx
  rw [← h.cover]
  exact Finset.mem_biUnion.mpr ⟨_,hp,Sym2.mem_toFinset.mpr hx⟩

private theorem inventory_fiber (R : Finset V) (M : V → Finset (Sym2 V)) (p : Sym2 V) :
    ((inventory R M).filter (fun a ↦ a.2=p)).card = (R.filter (fun r ↦ p∈M r)).card := by
  classical
  let F := R.filter (fun r ↦ p∈M r)
  have h : (inventory R M).filter (fun a ↦ a.2=p) = F.image (fun r ↦ (r,p)) := by
    ext ⟨r,q⟩
    simp [F]
    grind
  rw [h]
  exact Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)

private theorem packing_budget (n t J : ℕ) (hJ : J^2 ≤ n*t) :
    4*n + t^2 + 2*t^2*(J+(J+t+1)*t) ≤ 16*(n+t^7) := by
  rcases t with _|t
  · simp at *; omega
  let u := t + 1
  have hu : 1 ≤ u := Nat.le_add_left _ _
  change J^2 ≤ n*u at hJ
  change 4*n+u^2+2*u^2*(J+(J+u+1)*u) ≤ 16*(n+u^7)
  have h2 : u^2 ≤ u^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : u^3 ≤ u^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : u^4 ≤ u^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have hprod : J*u^3 ≤ n+u^7 := by
    by_cases hj : J ≤ u^4
    · calc J*u^3 ≤ u^4*u^3 := Nat.mul_le_mul_right _ hj
           _ = u^7 := by ring
           _ ≤ _ := by omega
    · have hj' : (J*u^3)*u ≤ n*u := calc
            (J*u^3)*u = J*u^4 := by ring
            _ ≤ J*J := Nat.mul_le_mul_left _ (by omega)
            _ ≤ n*u := by simpa [sq] using hJ
      have := Nat.le_of_mul_le_mul_right hj' (by omega)
      omega
  nlinarith [Nat.mul_le_mul_left J h2]

/-- On an arbitrary finite covered graph the cost is linear in the support and
at most polynomial in the size of the cover. -/
theorem cover_polynomial (E : Finset (Sym2 V)) (Y : Finset V) (hc : cover E Y) :
    cost E ≤ 16*((verts E).card + Y.card^7) := by
  classical
  obtain ⟨R,U,hRY,hR,hU,hbase⟩ := even_rows E Y hc
  choose! l M N hlu hnod hlen heq hdis hm hn hMcard hecard using fun r hr ↦
    match_template (U r) (hU r hr).2.1 (hU r hr).2.2
  have hmk : ∀ r∈R, M r ⊆ Y.sym2 := fun r hr ↦
    (hm r hr).subset_sym2.trans (Finset.sym2_mono (hU r hr).1)
  have hnk : ∀ r∈R, N r ⊆ Y.sym2 := fun r hr ↦
    (hn r hr).subset_sym2.trans (Finset.sym2_mono (hU r hr).1)
  obtain ⟨T,hT,J,hJ,hbal⟩ := signing R Y.sym2 M N Y.card hmk
    (fun r hr ↦ (hMcard r hr).trans (Finset.card_le_card (hU r hr).1)) hdis
  let S (r : V) := if r ∈ T then N r else M r
  let C (r : V) := M r ∪ N r
  let A := inventory R S
  have hs : ∀ r∈R, On (U r) (S r) := by
    intro r hr; dsimp [S]; split <;> first | exact hn r hr | exact hm r hr
  obtain ⟨hid,hsep⟩ := inventory_leg_edges R Y U S hRY (fun r hr ↦ (hU r hr).1) hs
  have hpack := pack_cost A T C Y.sym2 Y.card J (by
    rintro ⟨r,p⟩ ha
    obtain ⟨hr,hp⟩ := mem_inventory.mp ha
    dsimp [S] at hp
    split at hp <;> first | exact hnk r hr hp | exact hmk r hr hp) hsep
    (fun r hr ↦ Finset.union_subset (hmk r (hT hr)) (hnk r (hT hr)))
    (fun r hr ↦ by dsimp [C]; rw [← heq r (hT hr)]; exact (hecard r (hT hr)).trans (Finset.card_le_card (hU r (hT hr)).1))
    (fun p hp ↦ by dsimp; rw [inventory_fiber R S p]; exact hbal p hp)
    (fun r hr f hf hfA ↦ by
      have hrR := hT hr
      have he : C r = cycEdges (l r) := (heq r hrR).symm
      rw [he] at hf hfA ⊢
      apply lift_good _ _ (hnod r hrR) (le_trans (by decide) (hlen r hrR)) hf
      intro p hp hmem
      have hfa : (f p,p) ∈ A := hfA (Finset.mem_image_of_mem _ hp)
      have hfr := (mem_inventory.mp hfa).1
      apply Finset.disjoint_left.mp hRY hfr
      apply (hU r hrR).1
      rw [← hlu r hrR]
      exact List.mem_toFinset.mpr hmem)
  have hKs : Y.sym2.card ≤ Y.card^2 := by
    rw [Finset.sym2_eq_image]; exact Finset.card_image_le.trans (by rw [Finset.card_product, sq])
  change cost ((inventory R S).biUnion legs) ≤ _ at hpack
  rw [hid] at hpack
  have hj := hJ.trans (Nat.mul_le_mul_right Y.card hR)
  have htc := (Finset.card_le_card hT).trans hR
  have heb := Nat.mul_le_mul_right (J+(J+Y.card+1)*Y.card) (Nat.mul_le_mul_left 2 hKs)
  have htot := packing_budget (verts E).card Y.card J hj
  omega

end EG.SC
