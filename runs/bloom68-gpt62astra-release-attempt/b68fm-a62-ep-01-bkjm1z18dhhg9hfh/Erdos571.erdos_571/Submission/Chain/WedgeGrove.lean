import Submission.Chain.WedgeCore
import Submission.Chain.WedgeFinite
import Submission.Chain.WedgeModel

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A bounded forest of distinct tops, hubs, and ports inside a linear pool.
One top supplies many different hubs; each hub in turn supplies as many
*different* ports in the pool as required by all future incidences. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

private lemma reciprocal {H M} (S T : Finset ℕ) :
    (∑ x ∈ S, (friends H M T x).card) = ∑ z ∈ T, (friends H M S z).card := by
  unfold friends
  rw [transpose_count S T (Rich H M)]; apply sum_congr rfl; intro z _; congr 1; ext x
  simp only [mem_filter]; exact and_congr_right (fun _ ↦ ⟨rich_symm,rich_symm⟩)

/-- Select a top outside a forbidden set. Count the incidences after first
removing forbidden columns, so they never appear in the averaging step. -/
private theorem fresh_top {H o K L d M c} (D : Core H o K L d M) (hd : 0<d)
    {S : Finset ℕ} (hS : S ⊆ D.X) (hs : d ≤ c*S.card) (Q : Finset ℕ) (hQ : 2*L*Q.card ≤ d) :
    ∃ z ∉ Q, z ∈ D.X ∧ d ≤ (2*c*L*K)*(friends H M S z).card := by
  let T := D.X \ Q
  have hdeg (s : ℕ) (hm : s∈S) : d ≤ 2*L*(friends H M T s).card := by
    have he : friends H M T s = friends H M D.X s \ Q := by ext; simp [T,friends]; tauto
    have hl := card_le_card (subset_union_left (s₂ := Q) : friends H M D.X s ⊆ _)
    rw [← card_sdiff_add_card] at hl
    have h1 := (D.degree s (hS hm)).trans (Nat.mul_le_mul_left L hl)
    rw [he]; nlinarith only [h1,hQ]
  have mass : S.card*d ≤ 2*L*(∑ z ∈ T, (friends H M S z).card) := by
    rw [← reciprocal,mul_sum]; simpa only [sum_const,smul_eq_mul] using sum_le_sum hdeg
  have hne : T.Nonempty := by
    by_contra! he; have h0 : T = ∅ := by simpa using he
    simp [h0,hd.ne'] at mass; simp [mass] at hs; omega
  obtain ⟨z,hz,hm⟩ := sum_max T hne (fun z ↦ (friends H M S z).card)
  have hsmall : T.card ≤ K*d := (card_le_card sdiff_subset).trans D.small
  have hle := mass.trans (Nat.mul_le_mul_left (2*L) (hm.trans (Nat.mul_le_mul_right _ hsmall)))
  refine ⟨z,(mem_sdiff.mp hz).2,(mem_sdiff.mp hz).1, Nat.le_of_mul_le_mul_right (c:=d) ?_ hd⟩
  have h1 := Nat.mul_le_mul_right d hs
  have h2 := Nat.mul_le_mul_left c hle
  nlinarith only [h1,h2]

private lemma wedges_from_top {H : Host} {M : ℕ} (S : Finset ℕ) (z : ℕ) :
    M*(friends H M S z).card ≤ ∑ b ∈ H.nb z, (S ∩ H.nb b).card := by
  let T := friends H M S z
  calc M*T.card = ∑ _x ∈ T, M := by simp [mul_comm]
    _ ≤ ∑ x ∈ T, ((H.nb z).filter (fun b ↦ x ∈ H.nb b)).card := by
      apply sum_le_sum; intro x hx
      have hr := (mem_filter.mp hx).2.2
      apply hr.trans; apply card_le_card; intro b hb
      obtain ⟨hbz,hbx⟩ := mem_inter.mp hb
      obtain ⟨_,hxB⟩ := mem_filter.mp hbx
      have hxv : x ∈ H.verts := by
        rcases hxB with he|he; exact (H.valid _ he).1; exact (H.valid _ he).2.1
      exact mem_filter.mpr ⟨hbz,mem_filter.mpr ⟨hxv,Or.symm hxB⟩⟩
    _ = ∑ b ∈ H.nb z, (T.filter (· ∈ H.nb b)).card := by
      convert transpose_count T (H.nb z) (fun x b ↦ x ∈ H.nb b) using 2 <;> congr 1 <;> ext <;> simp
    _ ≤ _ := by
      apply sum_le_sum; intro b _; apply card_le_card; intro x hx
      exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

/-- A high rich degree into `S` pays for a new hub with `r` freshable
neighbors in `S`. The loss from `Q` is at most `#Q * K*d`. -/
private theorem fresh_hub {H o K L d M T} (D : Core H o K L d M) (hd : 0<d)
    {S : Finset ℕ} (hS : S ⊆ D.X) {z : ℕ} (hz : d ≤ T*(friends H M S z).card)
    (r : ℕ) (Q : Finset ℕ) (hM : T*K*(r+Q.card) < M) :
    ∃ b ∉ Q, b ∈ H.nb z ∧ r ≤ (S ∩ H.nb b).card := by
  by_contra! hn
  have hu : (∑ b ∈ H.nb z, (S ∩ H.nb b).card) ≤ (H.nb z).card*r + ((H.nb z).filter (· ∈ Q)).card*(K*d) := by
    calc _ ≤ ∑ b ∈ H.nb z, (r + if b ∈ Q then K*d else 0) := by
                apply sum_le_sum; intro b hb; split_ifs with h
                · have := (card_le_card (inter_subset_left : S ∩ H.nb b ⊆ S)).trans ((card_le_card hS).trans D.small); omega
                · have := hn b h hb; omega
         _ = _ := by simp [sum_add_distrib,filter_mem_eq_inter]
  have hq : ((H.nb z).filter (· ∈ Q)).card ≤ Q.card := card_le_card (fun _ h ↦ (mem_filter.mp h).2)
  have he := (wedges_from_top (H:=H) (M:=M) S z).trans (hu.trans (Nat.add_le_add (Nat.mul_le_mul_right r (D.bounded z)) (Nat.mul_le_mul_right _ hq)))
  have h1 := Nat.mul_le_mul_left M hz
  have h2 := Nat.mul_le_mul_left T he
  have h3 := Nat.mul_lt_mul_of_pos_right hM hd
  nlinarith only [h1,h2,h3]

structure Grove (H : Host) (X S : Finset ℕ) (I J K : Type) where
  val : Node I J K ↪ ℕ
  crown : ∀ i, val (.top i) ∈ X
  bud : ∀ ij, val (.hub ij) ∈ H.nb (val (.top ij.1))
  port : ∀ p, val (.leaf p) ∈ S ∩ H.nb (val (.hub (p.1,p.2.1)))

/-- Disjoint pools of labels combine to a single injection. -/
def sumEmb {I J : Type} (a : I ↪ ℕ) (b : J ↪ ℕ) (h : ∀ i j, a i ≠ b j) : I ⊕ J ↪ ℕ :=
  ⟨Sum.elim a b,by rintro (i|j) (i'|j') he
                   · exact congrArg Sum.inl (a.injective he)
                   · exact (h _ _ he).elim
                   · exact (h _ _ he.symm).elim
                   · exact congrArg Sum.inr (b.injective he)⟩

def nodeSplit {I J K : Type} : Node I J K ↪ I ⊕ (I × J) ⊕ (I × J × K) where
  toFun | .top i => .inl i | .hub p => .inr (.inl p) | .leaf p => .inr (.inr p)
  inj' := by rintro (_|_|_) (_|_|_) e <;> simp_all

/-- All finite budgets are chosen *before* the codegree threshold. `B` is a
bound for the set forbidden by earlier reservations. -/
theorem grove_exists (K L c B : ℕ) (I J E : Type) [Fintype I] [Fintype J] [Fintype E] :
    ∃ M₀ d₀ : ℕ, ∀ {H o d M} (D : Core H o K L d M), d₀ ≤ d → M₀ ≤ M →
      ∀ (S : Finset ℕ), S ⊆ D.X → d ≤ c*S.card → ∀ Q : Finset ℕ, Q.card ≤ B →
        ∃ g : Grove H D.X S I J E, ∀ a, g.val a ∉ Q := by
  classical
  let n := Fintype.card I
  let m := Fintype.card (I × J)
  let e := Fintype.card (I × J × E)
  let r := B+n+m+e
  let T := 2*c*L*K
  refine ⟨T*K*(r+r)+1, 2*L*(B+n)+1, ?_⟩
  intro H o d M D hd hM S hS hs Q hQ
  have hd' : 0<d := by omega
  obtain ⟨a,ha⟩ := reserve (ι:=I) Q (fun _ z ↦ z ∈ D.X ∧ d ≤ T*(friends H M S z).card) (by
    intro i U hu; exact fresh_top D hd' hS hs U ((Nat.mul_le_mul_left _ (show U.card ≤ B+n by dsimp [n]; omega)).trans (by omega)))
  let A := Q ∪ univ.image a
  have hA : A.card ≤ B+n := (card_union_le ..).trans (Nat.add_le_add hQ (by simpa [n] using (card_image_le (s:=univ) (f:=a))))
  obtain ⟨b,hb⟩ := reserve (ι:=I × J) A (fun p u ↦ u ∈ H.nb (a p.1) ∧ r ≤ (S ∩ H.nb u).card) (by
    intro p U hu
    apply fresh_hub D hd' hS (ha p.1).2.2 r U
    have hUr : U.card ≤ r := by dsimp [r,m]; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (T*K) (Nat.add_le_add_left hUr r)) (by omega))
  let Y := A ∪ univ.image b
  have hY : Y.card ≤ B+n+m := (card_union_le ..).trans (Nat.add_le_add hA (by simpa [m] using (card_image_le (s:=univ) (f:=b))))
  obtain ⟨s,hs'⟩ := reserve (ι:=I × J × E) Y (fun p x ↦ x ∈ S ∩ H.nb (b (p.1,p.2.1))) (by
    intro p U hu
    have hh := (hb (p.1,p.2.1)).2.2
    obtain ⟨x,hx,hxu⟩ := fresh_of_card (S := S ∩ H.nb (b (p.1,p.2.1))) (Q := U) (lt_of_lt_of_le (lt_of_lt_of_le hu (by dsimp [r,e]; omega)) hh)
    exact ⟨x,hxu,hx⟩)
  have ab (i j) : a i ≠ b j := fun h ↦ (hb j).1 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h⟩))
  have bs (j p) : b j ≠ s p := fun h ↦ (hs' p).1 (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩))
  have as' (i p) : a i ≠ s p := fun h ↦ (hs' p).1 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h⟩)))
  let v := nodeSplit.trans (sumEmb a (sumEmb b s bs) (by rintro i (j|p); exact ab i j; exact as' i p))
  refine ⟨⟨v,fun i ↦ (ha i).2.1,fun ij ↦ (hb ij).2.1,fun p ↦ (hs' p).2⟩,?_⟩
  rintro (i|j|p)
  · exact (ha i).1
  · exact fun h ↦ (hb j).1 (mem_union_left _ h)
  · exact fun h ↦ (hs' p).1 (mem_union_left _ (mem_union_left _ h))

end
end SC.Wedge
