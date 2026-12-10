import Submission.TrimOneCharge
import Submission.TrimOneSigns
import Submission.F96TrimLaw

/-! TrimOneActual. -/

open Finset EuclideanGeometry
open scoped ComplexConjugate
attribute [local instance low] Classical.propDecidable
noncomputable section
namespace Erdos104.TrimOneActual
open F96OrdinaryWall F96SupportLift TrimOneSigns

def Bar (q z : ℂ) : Prop := (q-z)*(conj q-conj z) = 1

private theorem bar_dist {q z : ℂ} (h : Bar q z) : dist q z = 1 := by
  rw [Bar, ←map_sub, Complex.mul_conj, ←Complex.ofReal_one, Complex.ofReal_inj, Complex.normSq_eq_norm_sq] at h
  rw [dist_eq_norm]; nlinarith only [h,norm_nonneg (q-z)]

private theorem bar_alternate {q a b : ℂ} (ha : Bar q a) (hb : Bar q b) :
    Bar (a+b-q) a ∧ Bar (a+b-q) b := by
  dsimp only [Bar] at *; constructor <;> simp only [map_sub,map_add] <;> (first | linear_combination hb | linear_combination ha)

private theorem pair_cap {a b : ℂ} (hab : a ≠ b) (Q : Finset ℂ)
    (h : ∀ q ∈ Q, Bar q a ∧ Bar q b) : Q.card ≤ 2 := by
  by_contra! hi; obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp hi
  have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex hab huv
    (bar_dist (h _ hu).1) (bar_dist (h _ hv).1) (bar_dist (h _ hw).1)
    (bar_dist (h _ hu).2) (bar_dist (h _ hv).2) (bar_dist (h _ hw).2)
  exact this.elim (fun he => huw he.symm) (fun he => hvw he.symm)

def OneBill : Prop := ∀ d j : ℕ, 0 < j → ∃ N, ∀ {ι : Type} (E : Finset ι) (a b c q : ι → ℂ) (n : ℕ),
  N ≤ n → (E.image a).card ≤ n → (E.image b).card ≤ n → (E.image c).card ≤ n →
  Set.InjOn q E → (∀ e ∈ E, rawTrue (a e) (b e) (c e) (q e)) →
  ∀ (F : Poly), F ≠ 0 → F.totalDegree ≤ d → j*(E.filter (fun e => value F (b e)=0)).card ≤ n^2

private theorem swap_star {a b c q : ℂ} (h : rawTrue a b c q) : rawTrue b a c q := by
  refine ⟨⟨h.1.2,h.1.1⟩,h.2.1,?_⟩
  intro he; apply h.2.2; linear_combination -he

private theorem fiber_le {ι : Type*} (E : Finset ι) (a b q : ι → ℂ)
    (hi : Set.InjOn q E) (S : ℂ → Finset ℂ) (r : ℂ)
    (hS : ∀ e ∈ E, a e+b e-q e=r → a e ∈ S r ∧ b e ∈ S r) :
    (E.filter (fun e => a e+b e-q e=r)).card ≤ (S r).card^2 := by
  rw [sq, ←card_product]
  apply card_le_card_of_injOn (fun e => (a e,b e)) (fun e he => mem_product.mpr (hS e (mem_filter.mp he).1 (mem_filter.mp he).2))
  intro e he u hu h
  apply hi (mem_filter.mp he).1 (mem_filter.mp hu).1
  have ha : a e = a u := congrArg Prod.fst h
  have hb : b e = b u := congrArg Prod.snd h
  have h₁ := (mem_filter.mp he).2; have h₂ := (mem_filter.mp hu).2
  linear_combination -h₁ + h₂ + ha + hb

theorem rawTrim (power : OneBill) : RawTrim := by
  intro k
  let r := 1536*(k+1)
  have hr : 0<r := by dsimp [r]; omega
  obtain ⟨N,hN⟩ := power (16*r) (3*(k+1)) (by omega)
  refine ⟨N,(64*r)^2,?_⟩
  intro ι E a b c q n hn hA hB hC hi h
  let X := E.image a ∪ E.image b
  have hX : X.card ≤ 2*n := (card_union_le ..).trans (by omega)
  obtain ⟨m,P,_,_,hp,hd,_,cap,vis⟩ := cut r hr X
  let W := wall P
  let F := E.filter (fun e => value W (a e) ≠ 0 ∧ value W (b e) ≠ 0)
  let Xo := X.filter fun z => value W z ≠ 0
  let o := fun e => a e+b e-q e
  let Q := F.image o
  let S := fun y => Xo.filter (Bar y)
  let G := Q.filter fun y => 2*(32*r) ≤ (S y).card
  let H := F.filter fun e => o e ∉ G
  have hpair (x y : ℂ) (hne : x ≠ y) : (Q.filter (fun z => x∈S z ∧ y∈S z)).card ≤ 2 := by
    apply pair_cap hne; intro z hz
    exact ⟨(mem_filter.mp (mem_filter.mp hz).2.1).2, (mem_filter.mp (mem_filter.mp hz).2.2).2⟩
  have chg : r^2 * (∑ y ∈ G, (S y).card^2) ≤ 4*(32*r)*(2*n)^2 :=
    TrimOneCharge.heavy_bound Xo Q (signs P) S ((card_filter_le ..).trans hX) (fun _ _ => filter_subset ..)
      (fun τ => (cap τ).trans hX) (fun y _ => vis y (S y) (fun _ hz => (mem_filter.mp hz).2)
        (fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2)) (fun x _ y _ => hpair x y)
  have hfib (y) : (F.filter (fun e => o e=y)).card ≤ (S y).card^2 := by
    apply fiber_le F a b q (hi.mono (filter_subset ..)) S y
    intro e he heq
    obtain ⟨he,ha,hb⟩ := mem_filter.mp he
    obtain ⟨oa,ob⟩ := bar_alternate (h e he).1.1 (h e he).1.2
    subst y
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem a he),ha⟩,oa⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem b he),hb⟩,ob⟩⟩
  let U := F.filter fun e => o e ∈ G
  have hU : U.card ≤ ∑ y ∈ G, (S y).card^2 := by
    rw [card_eq_sum_card_fiberwise (fun e (he : e ∈ U) => (mem_filter.mp he).2 : ∀ e ∈ U, o e ∈ G)]
    exact sum_le_sum fun y _ => (card_le_card <| filter_subset_filter _ (filter_subset ..)).trans (hfib y)
  have high : 3*k*U.card ≤ n^2 := by
    have hbig : r*(r*U.card) ≤ r*(512*n^2) := by
      nlinarith only [Nat.mul_le_mul_left (r^2) hU,chg]
    have hshort := Nat.le_of_mul_le_mul_left hbig hr
    have hmul : (512 * (3*k))*U.card ≤ r*U.card := Nat.mul_le_mul_right _ (by dsimp [r]; omega)
    nlinarith only [hmul,hshort]
  have hwallA := hN E b a c q n hn hB hA hC hi (fun e he => swap_star (h e he)) W hp hd
  have hwallB := hN E a b c q n hn hA hB hC hi h W hp hd
  let T := (E.filter (fun e => value W (a e)=0)) ∪ (E.filter (fun e => value W (b e)=0))
  have hT := card_union_le (E.filter (fun e => value W (a e)=0)) (E.filter (fun e => value W (b e)=0))
  have bill : (E\H).card ≤ T.card+U.card := by
    apply (card_le_card (t := T ∪ U) ?_).trans (card_union_le ..)
    intro e he; obtain ⟨he,hne⟩ := mem_sdiff.mp he
    by_cases ha : value W (a e)=0
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,ha⟩))
    by_cases hb : value W (b e)=0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,hb⟩))
    have hf : e ∈ F := mem_filter.mpr ⟨he,ha,hb⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hf,not_not.mp (fun hx => hne (mem_filter.mpr ⟨hf,hx⟩))⟩)
  have cost : k*(E\H).card ≤ n^2 := by
    change T.card ≤ _ at hT
    nlinarith only [hwallA,hwallB,high,Nat.mul_le_mul_left (3*k) hT,Nat.mul_le_mul_left (3*k) bill,
      Nat.zero_le (E.filter (fun e => value W (a e)=0)).card, Nat.zero_le (E.filter (fun e => value W (b e)=0)).card]
  refine ⟨H,(filter_subset ..).trans (filter_subset ..),cost,?_⟩
  intro y
  let F' := H.filter fun e => o e=y
  rcases F'.eq_empty_or_nonempty with hem | ⟨e,he⟩
  · change F'.card ≤ _; simp [hem]
  obtain ⟨he,ey⟩ := mem_filter.mp he
  obtain ⟨hef,hg⟩ := mem_filter.mp he
  have hy : y ∈ Q := ey ▸ mem_image_of_mem o hef
  have hsmall : (S y).card < 64*r := by
    have hl : ¬2*(32*r) ≤ (S y).card := fun hbig => hg (ey ▸ mem_filter.mpr ⟨hy,hbig⟩)
    omega
  apply (le_trans ?_ (hfib y)).trans (Nat.pow_le_pow_left hsmall.le 2)
  exact card_le_card (filter_subset_filter _ (filter_subset ..))

end Erdos104.TrimOneActual
