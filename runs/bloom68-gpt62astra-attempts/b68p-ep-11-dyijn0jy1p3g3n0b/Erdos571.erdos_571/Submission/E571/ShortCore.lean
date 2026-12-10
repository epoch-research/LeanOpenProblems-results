import Submission.E571.ShortPrep
import Submission.E571.ShortRouting

/-! Passing relation with two different degree scales, reserved tags, and a
finite minimum-degree subgraph on **actual host edges**. Quantifier order in
`prepared_of_not_thin` permits the required actual degree and link budgets to
be chosen after the uniform passing-density bound. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.ShortPrep
open PathTools SponsorCore ShortRouting

private theorem loss {V : Type*} (X U : Finset V) {u : V} (hu : u ∈ U) (hs : U ⊆ X) :
    (X \ U.erase u).card = (X \ U).card + 1 := by
  have h := card_sdiff_add_card_eq_card hs
  have h' := card_sdiff_add_card_eq_card ((erase_subset u U).trans hs)
  have := card_erase_add_one hu; omega

/-- Weighted peeling on the passing pairs. The two minimum degrees have their
own scales, and both parts are nonempty. -/
theorem pass_core {V Z : Type*} (R : V → Z → Prop) {X : Finset V} {W : Finset Z} {M D C : ℕ}
    (hM : 0 < M) (hD : 0 < D) (hX : X.card ≤ M) (hW : W.card ≤ D) (dense : M*D ≤ C * edges R X W) :
    ∃ U ⊆ X, ∃ W' ⊆ W, W'.Nonempty ∧ (∀ u ∈ U, D ≤ (4*C)*(W'.filter (R u)).card) ∧
        ∀ b ∈ W', M ≤ (4*C)*(U.filter (fun u => R u b)).card := by
  classical
  let pot (p : Finset V × Finset Z) := (4*C)*edges R p.1 p.2 + D*(X \ p.1).card + M*(W \ p.2).card
  let opts := X.powerset ×ˢ W.powerset
  have opt {U : Finset V} {T : Finset Z} (h : U ⊆ X) (h' : T ⊆ W) : (U,T) ∈ opts :=
    mem_product.mpr ⟨mem_powerset.mpr h,mem_powerset.mpr h'⟩
  obtain ⟨⟨U,T⟩,hm,hmax⟩ := exists_max_image opts pot ⟨_,opt (by rfl) (by rfl)⟩
  obtain ⟨hU,hT⟩ := mem_product.mp hm
  replace hU := mem_powerset.mp hU; replace hT := mem_powerset.mp hT
  refine ⟨U,hU,T,hT,?_,?_,?_⟩
  · have hm := hmax (X,W) (opt (by rfl) (by rfl))
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hm
    have ez : edges R U ∅ = 0 := by simp [edges]
    simp [pot,ez] at hm
    have hh : (X \ U).card ≤ M := (card_le_card sdiff_subset).trans hX
    nlinarith only [hm,Nat.mul_le_mul_left D hh,Nat.mul_le_mul_left M hW,dense,Nat.mul_pos hM hD]
  · intro u hu
    have h := hmax (U.erase u,T) (opt ((erase_subset ..).trans hU) hT)
    have e : (T.filter (R u)).card + edges R (U.erase u) T = edges R U T := add_sum_erase _ (fun x => (T.filter (R x)).card) hu
    dsimp only [pot] at h; rw [loss _ _ hu hU] at h
    nlinarith only [h,congrArg (fun n : ℕ => 4*C*n) e]
  · intro b hb
    have h := hmax (U,T.erase b) (opt hU ((erase_subset ..).trans hT))
    have e : (U.filter (fun u => R u b)).card + edges R U (T.erase b) = edges R U T := by
      rw [edges_swap R U (T.erase b),edges_swap R U T]; exact add_sum_erase _ (fun b => (U.filter (fun u => R u b)).card) hb
    dsimp only [pot] at h; rw [loss _ _ hb hT] at h
    nlinarith only [h,congrArg (fun n : ℕ => 4*C*n) e]

variable {β : ℝ} (H : HostSeq β)

theorem sponsors {i r A : ℕ} (hr : 1 ≤ r) {u b : H.V i} (hl : Link (H.G i) (r+1) A u b) :
    A < ((points H i r b).filter ((H.G i).Adj u)).card := by
  by_contra! hn
  obtain ⟨f,h₀,h₁,clean⟩ := hl _ hn
  let s := (0 : Fin (r+1)).succ
  have hs : s ≠ Fin.last (r+1) := fun h => by have : 1 = r+1 := congrArg Fin.val h; omega
  apply clean s (Fin.succ_ne_zero _) hs
  apply mem_filter.mpr
  exact ⟨mem_image.mpr ⟨⟨f.toHom.comp (dropFirst r).toHom,by simpa using h₁⟩,mem_univ _,rfl⟩,h₀ ▸ adj_first f.toHom⟩

/-- `rows` retain their passing guarantee into the whole `pool`, not just
into `J.point`. Neither reserved tags nor core sponsors are abstract colors. -/
structure Prepared (i r m C L A : ℕ) (w : H.V i) where
  pool : Finset (H.V i)
  rows : Finset (H.V i)
  reserved : Finset (H.V i)
  J : Core (H.G i) L
  pool_sub : pool ⊆ points H i r w
  rows_sub : rows ⊆ (H.G i).neighborFinset w
  reserved_sub : reserved ⊆ (H.G i).neighborFinset w
  rows_nonempty : rows.Nonempty
  card_reserved : reserved.card = m
  free_rows : Disjoint rows reserved
  point_sub : J.point ⊆ pool
  free_sponsors : Disjoint J.sponsor reserved
  pass_reserved (u) : u ∈ pool → ∀ b ∈ reserved, Link (H.G i) (r+1) A u b
  point_deg (u) : u ∈ pool → H.K*H.d i ≤ C*(rows.filter (Link (H.G i) (r+1) A u)).card
  row_deg (b) : b ∈ rows → (H.K*H.d i)^r ≤ C*(pool.filter (fun u => Link (H.G i) (r+1) A u b)).card

private theorem filter_sdiff_card {V : Type*} [DecidableEq V] (W T : Finset V) (hTW : T ⊆ W) (p : V → Prop) :
    ((W \ T).filter p).card + (T.filter p).card = (W.filter p).card := by
  rw [show ((W \ T).filter p) = W.filter p \ T.filter p by ext z; simp; tauto,
    card_sdiff_add_card_eq_card (filter_subset_filter _ hTW)]

set_option maxHeartbeats 500000 in
/-- All density factors, including those for the tag list, are fixed before
asking for a core of degree `L` or for links with threshold `A₀`. -/
theorem prepared_of_not_thin {r : ℕ} (hr : 1 ≤ r) (arm : H.Light r) (bad : ¬ H.Thin (r+1) (r+1)) (m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ L A₀ D₀ : ℕ, ∃ (i A : ℕ) (w : H.V i), A₀ ≤ A ∧ D₀ ≤ H.K*H.d i ∧
      Nonempty (Prepared H i r m C L A w) := by
  classical
  obtain ⟨c,hc,piv⟩ := pivot_of_not_thin H arm bad
  let N := 2*c*(2*(2*c))^m
  let C := 4*(N*(2*(2*c)))
  refine ⟨C,by dsimp [C,N]; positivity,?_⟩
  intro L A₀ D₀
  let J := C*(L+1)
  let A := A₀+J+L+m
  obtain ⟨i,w,hd,hed⟩ := piv A (D₀+2*(2*c)*m+1)
  let D := H.K*H.d i
  let M := D^r
  let G := H.G i
  let R := Link G (r+1) A
  let X := points H i r w
  let W := G.neighborFinset w
  have hD : 0 < D := by change _ ≤ D at hd; omega
  have hM : 0 < M := pow_pos hD _
  have hw : W.card ≤ D := (G.card_neighborFinset_eq_degree _).le.trans (H.degHi i w)
  have hx : X.card ≤ M := card_points H i r w
  have dense : M*D ≤ c * edges R X W := by simpa only [pow_succ] using hed
  obtain ⟨U₀,hs₀,hsize,high⟩ := high_points R hD hx hw dense
  obtain ⟨T,hTW,hT,U,hsU,hU,hres⟩ := reserve R m hD hM (by change _ ≤ D at hd; omega) hw hsize high
  have fresh (u) (hu : u ∈ U) : D ≤ 2*(2*c)*((W \ T).filter (R u)).card := by
    have h₁ := high u (hsU hu)
    have e : ((W \ T).filter (R u)).card + (T.filter (R u)).card = (W.filter (R u)).card := by
      exact filter_sdiff_card W T hTW (R u)
    have h₂ := (card_filter_le T (R u)).trans_eq hT
    change _ ≤ D at hd
    nlinarith only [h₁,congrArg (fun x : ℕ => 2*(2*c)*x) e,Nat.mul_le_mul_left (2*(2*c)) h₂,hd]
  have he : U.card*D ≤ 2*(2*c)*edges R U (W \ T) := by simpa [edges,mul_sum] using sum_le_sum fresh
  have dense' : M*D ≤ (N*(2*(2*c)))*edges R U (W \ T) := calc
    _ ≤ (N*U.card)*D := Nat.mul_le_mul_right _ hU
    _ = N*(U.card*D) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ he).trans_eq (by ring)
  obtain ⟨P,hPU,W',hW',hn,hp,hb⟩ := pass_core R hM hD ((card_le_card (hsU.trans hs₀)).trans hx)
    ((card_le_card sdiff_subset).trans hw) dense'
  obtain ⟨b,hbm⟩ := hn
  let B := P.filter (fun u => R u b)
  let Y := points H i r b \ T
  have hbig : M ≤ C*B.card := hb b hbm
  have deg (u) (hu : u ∈ B) : J+L ≤ (Y.filter (G.Adj u)).card := by
    have h := sponsors H hr (mem_filter.mp hu).2
    have hle := card_le_card_sdiff_add_card (s := (points H i r b).filter (G.Adj u)) (t := T)
    rw [show (points H i r b).filter (G.Adj u) \ T = Y.filter (G.Adj u) by ext z; simp [Y]; tauto,hT] at hle
    change A < ((points H i r b).filter (G.Adj u)).card at h
    dsimp only [A] at h; omega
  obtain ⟨P',hP',Y',hY',l,ri,loss⟩ := SponsorCore.peel G.Adj B Y L J deg
  have non : P'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sdiff_empty] at loss
    have small : Y.card ≤ M := (card_le_card sdiff_subset).trans (card_points H i r b)
    have hless : L*M < (L+1)*M := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hM
    have hle := (Nat.mul_le_mul_left (L+1) hbig).trans_eq (show (L+1)*(C*B.card) = J*B.card by dsimp only [J]; ring)
    exact hless.not_ge (hle.trans (loss.trans (Nat.mul_le_mul_left _ small)))
  let core : Core G L := ⟨P',Y',non,l,fun y hy => by simpa only [G.adj_comm] using ri y hy⟩
  refine ⟨i,A,w,by dsimp only [A]; omega,by change _ ≤ D at hd; omega,⟨{
    pool := P, rows := W', reserved := T, J := core, pool_sub := hPU.trans (hsU.trans hs₀)
    rows_sub := hW'.trans sdiff_subset, reserved_sub := hTW, rows_nonempty := ⟨b,hbm⟩, card_reserved := hT
    free_rows := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (hW' hy)).2
    point_sub := hP'.trans (filter_subset ..)
    free_sponsors := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (hY' hy)).2
    pass_reserved := fun u hu => hres u (hPU hu), point_deg := hp, row_deg := hb }⟩⟩

end Erdos571.Upper.ShortPrep
