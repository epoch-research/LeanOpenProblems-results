import Submission.Proof.FiberSweepAlgebra
import Submission.Proof.FiberSweepMovie
import Submission.Proof.PacketBlockDeriv

/-! True-site accounting. Neither a scalar crossing nor a coincidence at a
pole is a contact. Small positive-ray displacement creates no false contact
on the entire active drawing when the transverse equality pools are finite. -/
namespace Research104.FiberSweep
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSimpArgs false
variable {G X M : Type*} [Fintype G] [Fintype X] [Fintype M]

/-- Bill for simultaneous collision blocks. One nominated site per distinct
ordinate at a base. The cardinal sum counts ORDERED pairs of different active
labels at the site, even at a multiple contact. -/
theorem contacts (f : G → Graph) (x : X → ℂ) (hx : Function.Injective x) (D : ℕ)
    (hd : ∀ i, (f i).num.natDegree ≤ D ∧ (f i).den.natDegree ≤ D)
    (ne : ∀ i j, i≠j → (f i).Distinct (f j)) (base : M → X) (ord : M → ℂ)
    (site : Function.Injective fun m => (base m,ord m)) (B : M → Finset G)
    (real : ∀ m i, i ∈ B m → (f i).den.eval (x (base m)) ≠ 0 ∧ (f i).val (x (base m))=ord m) :
    (∑ m, (B m).card*((B m).card-1)) ≤ 2*D*Fintype.card G^2 := by
  let pairs (m : M) := ((B m) ×ˢ (B m)).filter (fun ij => ij.1 ≠ ij.2)
  let hits (u : X) := ((univ : Finset (G × G)).filter fun ij => ij.1 ≠ ij.2 ∧ (f ij.1).Hit (f ij.2) (x u))
  have sz (m : M) : (pairs m).card=(B m).card*((B m).card-1) := by
    rw [card_eq_sum_card_fiberwise (t := B m) (f := Prod.fst) (fun _ hi => (mem_product.mp (mem_filter.mp hi).1).1)]
    conv_rhs => rw [←Nat.nsmul_eq_mul,←sum_const]
    apply sum_congr rfl; intro g hg
    rw [←card_erase_of_mem hg]
    apply card_bij (fun ij _ => ij.2)
    · rintro ⟨i,j⟩ h; simp [pairs] at h; exact mem_erase.mpr ⟨h.2 ▸ Ne.symm h.1.2,h.1.1.2⟩
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' eq; have := (mem_filter.mp h).2; have := (mem_filter.mp h').2; grind
    · intro j hj; refine ⟨(g,j),?_,rfl⟩; simpa [pairs,hg,ne_comm,and_comm] using mem_erase.mp hj
  let src := univ.sigma pairs
  let dst := univ.sigma hits
  let map (z : Σ _ : M,G×G) : Σ _ : X,G×G := ⟨base z.1,z.2⟩
  have bill : src.card ≤ dst.card := by
    apply card_le_card_of_injOn map
    · rintro ⟨m,i,j⟩ hm; obtain ⟨h,neq⟩ := mem_filter.mp (mem_sigma.mp hm).2
      obtain ⟨ni,ei⟩ := real m _ (mem_product.mp h).1; obtain ⟨nj,ej⟩ := real m _ (mem_product.mp h).2
      exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,neq,ni,nj,ei.trans ej.symm⟩⟩
    · rintro ⟨m,i,j⟩ hm ⟨m',i',j'⟩ hn eq
      have ex : base m=base m' := congrArg Sigma.fst eq
      have ep : (i,j)=(i',j') := congrArg (fun z : Σ _ : X,G×G => z.2) eq
      cases ep
      have e := (real m i (mem_product.mp (mem_filter.mp (mem_sigma.mp hm).2).1).1).2
      have e' := (real m' i (mem_product.mp (mem_filter.mp (mem_sigma.mp hn).2).1).1).2
      rw [ex] at e; obtain rfl := site (Prod.ext ex (e.symm.trans e')); rfl
  simp only [src,dst,card_sigma,sz] at bill; exact bill.trans (global_meetings f x hx D hd ne)

/-- A finite transverse collision pool only enters the CHOICE of a radius.
No cardinality of this pool occurs in the visit or loss bound. A point is
`(u,v)` in the straightened chart; only the second coordinate moves. -/
theorem no_false {A : Type*} (y : G → A → ℝ×ℝ) (active : G → A → Prop)
    (E : Finset A) (pool : ∀ i j x, i≠j → active i x → active j x → (y i x).1=(y j x).1 → x ∈ E) :
    ∃ ε>0, ∀ i j x, active i x → active j x → ∀ r ∈ Set.Ioo 0 ε, ∀ s ∈ Set.Ioo 0 ε,
      ((y i x).1,(y i x).2+r)=((y j x).1,(y j x).2+s) → y i x=y j x := by
  let T := (univ : Finset (G×G)) ×ˢ E
  let gap (z : (G×G)×A) := |(y z.1.1 z.2).2-(y z.1.2 z.2).2|
  let price (z : T) := if 0<gap z then gap z else 1
  obtain ⟨ε,hε,less⟩ := PacketBlock.common_small price (by intro z; dsimp [price]; split <;> positivity)
  refine ⟨ε,hε,?_⟩; intro i j x hi hj r hr s hs eq
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq; apply Prod.ext ex
  by_contra n; have diff : i≠j := fun h => n (h ▸ rfl)
  let z : T := ⟨((i,j),x),mem_product.mpr ⟨mem_univ _,pool _ _ _ diff hi hj ex⟩⟩
  have pos : 0<gap z := abs_pos.mpr (sub_ne_zero.mpr n)
  have l := less z; simp only [price,if_pos pos] at l
  change ε < |(y i x).2-(y j x).2| at l
  rw [show (y i x).2-(y j x).2=s-r by linarith] at l; rcases lt_abs.mp l with h|h <;> linarith [hr.1,hr.2,hs.1,hs.2]

end
end Research104.FiberSweep
