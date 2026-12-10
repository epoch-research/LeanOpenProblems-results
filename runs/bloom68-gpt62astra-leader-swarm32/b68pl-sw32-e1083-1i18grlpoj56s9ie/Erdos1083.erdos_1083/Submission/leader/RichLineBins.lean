import Submission.WallJump
import Submission.CellIncidence
import Submission.HamPartition
import Submission.BorsukUlam

/-! # A cubical bound for bins of clipped line intersections in three-space

When the labels and their directions have arisen from ordered segment
matches, the clipping condition is supplied by discarding rich carrier
lines on the physical side.  The proof here needs no ruled-surface theory.
-/

noncomputable section
namespace Erdos1083.RichLineBins
open MvPolynomial WallJump Erdos1083.Partition
open scoped Finset BigOperators

abbrev Pt := Fin 3 → ℝ

private theorem card_signs_one_variable {J : Type*} [Fintype J] (p : J → Polynomial ℝ)
    (S : Finset (J → Bool)) (realize : ∀ b ∈ S, ∃ t : ℝ, ∀ j,
      if b j then 0 < (p j).eval t else (p j).eval t < 0) :
    S.card ≤ (∏ j, p j).natDegree + 1 := by
  classical
  by_cases hs : S.Nonempty; swap; simp_all
  obtain ⟨b0,hb0⟩ := hs
  choose! t ht using realize
  let Q := ∏ j,p j
  have hne (b) (hb : b ∈ S) (i) : (p i).eval (t b) ≠ 0 := by
    specialize ht b hb i
    cases h : b i <;> simp [h] at ht <;> linarith
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ he ↦ hne b0 hb0 i (by simp [he])
  let R := Q.roots.toFinset
  let F (u : ℝ) := R.filter (· < u)
  have hR : R.card ≤ Q.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have root {u v : ℝ} (huv : u ≤ v) {i : J}
      (hflip : ((p i).eval u < 0 ∧ 0 < (p i).eval v) ∨
        (0 < (p i).eval u ∧ (p i).eval v < 0)) : (F u).card < (F v).card := by
    have hr : ∃ z ∈ Set.Icc u v, (p i).eval z = 0 := by
      rcases hflip with he | he
      · exact intermediate_value_Icc huv (p i).continuous.continuousOn ⟨he.1.le,he.2.le⟩
      · exact intermediate_value_Icc' huv (p i).continuous.continuousOn ⟨he.2.le,he.1.le⟩
    obtain ⟨z,hz,hze⟩ := hr
    have hzv : z < v := lt_of_le_of_ne hz.2 <| by rintro rfl; rcases hflip with h|h <;> linarith
    have hzR : z ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr <| by
      change (∏ j, p j).eval z = 0
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) hze)
    have hsub : F u ⊆ F v := fun z hz ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans_le huv⟩
    apply Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).2 ?_
    exact ⟨z,Finset.mem_filter.mpr ⟨hzR,hzv⟩, fun hz' ↦ hz.1.not_gt (Finset.mem_filter.mp hz').2⟩
  have hinj {b c} (hb : b ∈ S) (hc : c ∈ S) (hbc : t b ≤ t c) (h : (F (t b)).card = (F (t c)).card) : b=c := by
    funext i
    have h1 := ht b hb i; have h2 := ht c hc i
    cases e : b i <;> cases e' : c i <;> try rfl
    · exact False.elim <| h.not_lt (root hbc (i:=i) (Or.inl ⟨by simpa [e] using h1, by simpa [e'] using h2⟩))
    · exact False.elim <| h.not_lt (root hbc (i:=i) (Or.inr ⟨by simpa [e] using h1, by simpa [e'] using h2⟩))
  calc
    _ ≤ (Finset.range (Q.natDegree+1)).card := Finset.card_le_card_of_injOn (fun b ↦ (F (t b)).card)
      (fun _ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le ..).trans hR))) fun b hb c hc h ↦ by
        rcases le_total (t b) (t c) with ht | ht
        · exact hinj hb hc ht h
        · exact (hinj hc hb ht h.symm).symm
    _ = _ := by simp [Q]

private theorem exists_scale (n r : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    ∃ j : ℕ, 32*n ≤ 2^j*r ∧ 2^j*r ≤ 128*n := by
  let q := 128*n/r
  have hq : q ≠ 0 := by
    have : r ≤ 128*n := by omega
    exact Nat.ne_of_gt ((Nat.one_le_div_iff hr).mpr this)
  have h₁ := Nat.pow_log_le_self 2 hq
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  rw [pow_succ] at h₂
  obtain h := (Nat.div_lt_iff_lt_mul hr).mp h₂
  exact ⟨Nat.log 2 q, by nlinarith, Nat.mul_le_of_le_div r _ _ h₁⟩

/-- Specialization of the sign-partition theorem: present the off-wall data as
ordinary fibers of a deterministic sign function. -/
private theorem dyadic_partition (P : Finset Pt) (j : ℕ) :
    ∃ (p : Fin (j*3) → MvPolynomial (Fin 3) ℝ),
      (∀ i, p i ≠ 0) ∧ (∑ i, (p i).totalDegree) ≤ 18*(2^j) ∧
      let O := P.filter (fun x ↦ eval x (∏ i, p i) ≠ 0)
      let sig := fun x i ↦ decide (0 < eval x (p i))
      ∀ b, (2^j)^3*(O.filter (fun x ↦ sig x = b)).card ≤ P.card := by
  classical
  have hD : DenseProjection (Set.univ : Set Pt) (id : Fin 3 → Fin 3) := by
    intro p h; apply MvPolynomial.funext; intro z; simpa using h z (Set.mem_univ z)
  obtain ⟨p,hp,hd,hc⟩ := exists_polynomial_partition Tucker.cube_antipodal_zero
    (by decide : 0<3) _ _ hD P j
  refine ⟨p,fun i he ↦ ?_, ?_, ?_⟩
  · obtain ⟨x,_,hx⟩ := hp i; simp [he] at hx
  · norm_num at hd ⊢; omega
  · dsimp only
    intro b
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans (hc b)
    intro x hx
    obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
    obtain ⟨hpx,hO⟩ := Finset.mem_filter.mp hx
    change eval x (∏ i, p i) ≠ 0 at hO
    rw [map_prod,Finset.prod_ne_zero_iff] at hO
    refine Finset.mem_filter.mpr ⟨hpx,fun i ↦ ?_⟩
    have h := congrFun hs i
    change decide (0 < eval x (p i)) = b i at h
    cases hi : b i with
    | false => simp only [Bool.false_eq_true,reduceIte]; exact lt_of_le_of_ne (not_lt.mp (by simpa [hi] using h)) (hO i (Finset.mem_univ _))
    | true => simpa [hi] using h

/-- Arithmetic form of the open-cell estimate (integer parameters, no roots). -/
private theorem open_solver (n r B O M I N : ℕ) (hb : 0 < B)
    (hBr : 32*n ≤ B*r) (hBr' : B*r ≤ 128*n) (hN : N ≤ n^2)
    (hO : M ≤ 2*O) (hI : O*r ≤ I)
    (hcs : B^3*(I-19*B*N)^2 ≤ 19*B*N*M^2) : M*r^2 ≤ 10000*n^3 := by
  let z := I-19*B*N
  have h₁ : (B*z)^2 ≤ (5*n*M)^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=B) _ hb
    calc B*(B*z)^2 = B^3*z^2 := by ring
         _ ≤ 19*B*N*M^2 := hcs
         _ ≤ 19*B*n^2*M^2 := by gcongr
         _ ≤ B*(5*n*M)^2 := by ring_nf; omega
  have h₂ : B*z ≤ 5*n*M := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 h₁
  have hI' : I ≤ z + 19*B*N := by dsimp [z]; omega
  have h₃ : B*(r*M) ≤ 10*(n*M) + 38*(B*(B*N)) := by
    calc
      _ ≤ B*(r*(2*O)) := Nat.mul_le_mul_left _ <| Nat.mul_le_mul_left _ hO
      _ = 2*B*(O*r) := by ring
      _ ≤ 2*B*I := Nat.mul_le_mul_left _ hI
      _ ≤ 2*B*(z+19*B*N) := Nat.mul_le_mul_left _ hI'
      _ = 2*(B*z) + 38*(B*(B*N)) := by ring
      _ ≤ _ := by
        rw [show 10*(n*M)=2*(5*n*M) by ring]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) _
  have h₄ : 32*(n*M) ≤ B*(r*M) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right M hBr
  have h₅ : B*(r*M) ≤ 76*(B*(B*N)) := by omega
  have h₆ : r*M ≤ 76*(B*N) := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using h₅) hb
  calc
    M*r^2 = (r*M)*r := by ring
    _ ≤ (76*(B*N))*r := Nat.mul_le_mul_right _ h₆
    _ = 76*(B*r)*N := by ring
    _ ≤ 76*(128*n)*n^2 := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- In a single richness bin, `P` are points in three-dimensional affine space;
`L` label lines and `I x` are incident labels. At each point `x` in the bin an
arbitrary subset `E x` of ordered pairs is retained. Whenever a set `U` of
more than `T` incident labels at `x` has directions in one plane, no retained
pair is entirely in `U`. If every point has between `r` and `2*r` labels
and `r ≥ 2*T`, then the number of points times the minimum retained-pair
count is at most `40000*n^3` (with `|L| ≤ n²` and `r ≤ n`). -/
theorem clipped_bin_bound {ι : Type*} [DecidableEq ι]
    (P : Finset Pt) (L : Finset ι) (a v : ι → Pt) (I : Pt → Finset ι)
    (E : Pt → Finset (ι × ι)) (n r T e : ℕ)
    (hrpos : 0 < r) (hrn : r ≤ n) (hTr : 2*T ≤ r) (hN : L.card ≤ n^2)
    (hr : ∀ x ∈ P, r ≤ (I x).card ∧ (I x).card ≤ 2*r)
    (hEcard : ∀ x ∈ P, e ≤ (E x).card) (hE : ∀ x ∈ P, E x ⊆ I x ×ˢ I x)
    (hI : ∀ x ∈ P, I x ⊆ L)
    (hInc : ∀ x ∈ P, ∀ l ∈ I x, ∃ t : ℝ, a l + t • v l = x)
    (huniq : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      l ∈ I x → l ∈ I y → l' ∈ I x → l' ∈ I y → l=l')
    (hclip : ∀ x ∈ P, ∀ U ⊆ I x, ∀ w : Pt, w ≠ 0 →
      (∀ l ∈ U, ∑ i, w i * v l i = 0) → T < U.card →
      ∀ z ∈ E x, z.1 ∉ U ∨ z.2 ∉ U) :
    P.card * e ≤ 40000*n^3 := by
  classical
  obtain ⟨j,hBr,hBr'⟩ := exists_scale n r hrpos hrn
  let B := 2^j
  have hB : 0 < B := by dsimp [B]; positivity
  change 32*n ≤ B*r at hBr
  change B*r ≤ 128*n at hBr'
  obtain ⟨p,hp,hD,hbalance⟩ := dyadic_partition P j
  let f := ∏ i,p i
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i
  have hfD : f.totalDegree ≤ 18*B := (totalDegree_finsetProd ..).trans hD
  let O := P.filter (fun x ↦ eval x f ≠ 0)
  let W := P.filter (fun x ↦ eval x f = 0)
  have hWO : W.card + O.card = P.card := Finset.card_filter_add_card_filter_not _
  by_cases hW : P.card ≤ 2*W.card
  · have hWsub : W ⊆ P := Finset.filter_subset ..
    have hwall := wall_goodPairs_le f hf a v W L I E T (2*r) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ hI x (hWsub hx)) (fun x hx ↦ hInc x (hWsub hx)) (fun x hx ↦ hE x (hWsub hx))
      (fun x hx ↦ ⟨hTr.trans (hr x (hWsub hx)).1, (hr x (hWsub hx)).2⟩) (fun x hx ↦ hclip x (hWsub hx))
    have hel : W.card*e ≤ ∑ x ∈ W, (E x).card := by
      simpa using (Finset.sum_le_sum fun x hx ↦ hEcard x (hWsub hx))
    calc
      _ ≤ (2*W.card)*e := Nat.mul_le_mul_right _ hW
      _ = 2*(W.card*e) := by ring
      _ ≤ 2*(2*(2*r)*L.card*f.totalDegree) := Nat.mul_le_mul_left _ (hel.trans hwall)
      _ ≤ 2*(2*(2*r)*n^2*(18*B)) := by gcongr
      _ = 144*(B*r)*n^2 := by ring
      _ ≤ 144*(128*n)*n^2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  · let sig (x : Pt) (i : Fin (j*3)) := decide (0 < eval x (p i))
    let C (b : Fin (j*3) → Bool) := O.filter (fun x ↦ sig x = b)
    let A b l := (C b).filter (fun x ↦ l ∈ I x)
    let S : Finset (Fin (j*3) → Bool) := Finset.univ
    have hC : ∑ b ∈ S, (C b).card = O.card := by simp [S,C,Finset.sum_card_fiberwise_eq_card_filter]
    have hsub {b x} (h : x ∈ C b) : x ∈ P := (Finset.mem_filter.mp ((Finset.mem_filter.mp h).1)).1
    have hline : ∀ l ∈ L, (S.filter (fun b ↦ (A b l).Nonempty)).card ≤ 19*B := by
      intro l hl
      let q i := restrictLine (a l) (v l) (p i)
      have ht : ∀ b ∈ S.filter (fun b ↦ (A b l).Nonempty), ∃ t : ℝ, ∀ i,
           if b i then 0 < (q i).eval t else (q i).eval t < 0 := by
        intro b hb
        obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hb).2
        obtain ⟨hcx,hil⟩ := Finset.mem_filter.mp hx
        obtain ⟨t,ht⟩ := hInc x (hsub hcx) l hil
        obtain ⟨hox,hsig⟩ := Finset.mem_filter.mp hcx
        have ho : eval x (∏ i,p i) ≠ 0 := (Finset.mem_filter.mp hox).2
        rw [map_prod,Finset.prod_ne_zero_iff] at ho
        refine ⟨t,fun i ↦ ?_⟩
        dsimp only [q]
        rw [eval_restrictLine,ht]
        have hs := congrFun hsig i
        change decide (0 < eval x (p i)) = b i at hs
        cases hh : b i with
        | false => exact lt_of_le_of_ne (not_lt.mp (by simpa [hh] using hs)) (ho i (Finset.mem_univ _))
        | true => simpa [hh] using hs
      have hu := card_signs_one_variable q _ ht
      have hq : (∏ i,q i).natDegree ≤ 18*B := (Polynomial.natDegree_prod_le ..).trans
        ((Finset.sum_le_sum fun i _ ↦ natDegree_restrictLine_le (p i) (a l) (v l)).trans hD)
      omega
    let Iopen := ∑ b ∈ S, ∑ l ∈ L, (A b l).card
    have hcs := CellIncidence.balanced_surplus_sq S L C A P.card (B^3) (19*B)
      (hC.le.trans (Finset.card_filter_le ..)) (fun b _ ↦ hbalance b) hline (fun b _ l _ ↦ Finset.filter_subset ..)
      (by
        intro b _ l hl l' hl' x hx y hy hxy hx' hy'
        obtain ⟨hcx,hil⟩ := Finset.mem_filter.mp hx
        obtain ⟨hcy,hjl⟩ := Finset.mem_filter.mp hy
        exact huniq l hl l' hl' x (hsub hcx) y (hsub hcy) hxy hil hjl
          (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2)
    have hiopen : O.card*r ≤ Iopen := by
      rw [← hC,Finset.sum_mul]
      apply Finset.sum_le_sum; intro b _
      calc
        (C b).card*r ≤ ∑ x ∈ C b, (I x).card := by simpa using Finset.sum_le_sum (fun x hx ↦ (hr x (hsub hx)).1)
        _ = ∑ x ∈ C b, (L.filter (fun l ↦ l ∈ I x)).card := by
          apply Finset.sum_congr rfl; intro x hx
          congr 1
          ext l
          simp only [Finset.mem_filter]
          exact ⟨fun h ↦ ⟨hI x (hsub hx) h,h⟩,And.right⟩
        _ = ∑ l ∈ L, (A b l).card := by simp_rw [A,Finset.card_filter]; exact Finset.sum_comm
    have ho : P.card ≤ 2*O.card := by omega
    have hbound := open_solver n r B O.card P.card Iopen L.card hB hBr hBr' hN ho hiopen hcs
    obtain ⟨x,hx⟩ : P.Nonempty := by_contra fun h ↦ hW (by simp [Finset.not_nonempty_iff_eq_empty.mp h])
    have he : e ≤ 4*r^2 := calc
      e ≤ (I x ×ˢ I x).card := (hEcard x hx).trans (Finset.card_le_card (hE x hx))
      _ ≤ (2*r)*(2*r) := by rw [Finset.card_product]; exact Nat.mul_le_mul (hr x hx).2 (hr x hx).2
      _ = _ := by ring
    calc _ ≤ P.card*(4*r^2) := Nat.mul_le_mul_left _ he
         _ = 4*(P.card*r^2) := by ring
         _ ≤ 4*(10000*n^3) := Nat.mul_le_mul_left _ hbound
         _ = _ := by ring

/-- Summed version for all points with at least `4*T` incident labels, with
only a double logarithmic loss. Empty bins and points with no retained pairs
are allowed. -/
theorem clipped_rich_bound {ι : Type*} [DecidableEq ι]
    (P : Finset Pt) (L : Finset ι) (a v : ι → Pt) (I : Pt → Finset ι)
    (E : Pt → Finset (ι × ι)) (n T : ℕ)
    (hN : L.card ≤ n^2) (hr : ∀ x ∈ P, 4*T ≤ (I x).card ∧ (I x).card ≤ n)
    (hE : ∀ x ∈ P, E x ⊆ I x ×ˢ I x) (hI : ∀ x ∈ P, I x ⊆ L)
    (hInc : ∀ x ∈ P, ∀ l ∈ I x, ∃ t : ℝ, a l + t • v l = x)
    (huniq : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      l ∈ I x → l ∈ I y → l' ∈ I x → l' ∈ I y → l=l')
    (hclip : ∀ x ∈ P, ∀ U ⊆ I x, ∀ w : Pt, w ≠ 0 →
      (∀ l ∈ U, ∑ i, w i * v l i = 0) → T < U.card →
      ∀ z ∈ E x, z.1 ∉ U ∨ z.2 ∉ U) :
    ∑ x ∈ P, (E x).card ≤ ((Nat.log 2 n+1)*(Nat.log 2 (n^2)+1))*(80000*n^3) := by
  classical
  let Y := P.filter (fun x ↦ (E x).card ≠ 0)
  let B := Finset.range (Nat.log 2 n+1) ×ˢ Finset.range (Nat.log 2 (n^2)+1)
  let g (x : Pt) := (Nat.log 2 (I x).card,Nat.log 2 (E x).card)
  let V (b : ℕ×ℕ) := Y.filter (fun x ↦ g x = b)
  have hei {x} (hx : x ∈ P) : (E x).card ≤ (I x).card^2 := by
    simpa [sq] using Finset.card_le_card (hE x hx)
  have hkey : ∀ x ∈ Y, g x ∈ B := by
    intro x hx
    have hp := (Finset.mem_filter.mp hx).1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (hr x hp).2)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ((hei hp).trans (Nat.pow_le_pow_left (hr x hp).2 _))))⟩
  have hbin {b : ℕ×ℕ} : ∑ x ∈ V b,(E x).card ≤ 80000*n^3 := by
    by_cases hb : (V b).Nonempty; swap; simp_all
    obtain ⟨x₀,h₀⟩ := hb
    have hsub : V b ⊆ P := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
    have hbounds {x} (hx : x ∈ V b) :
        (2^b.1 ≤ (I x).card ∧ (I x).card ≤ 2*(2^b.1)) ∧
        (2^b.2 ≤ (E x).card ∧ (E x).card ≤ 2*(2^b.2)) := by
      have hepos := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hipos : (I x).card ≠ 0 := fun h ↦ hepos (by simpa [h] using hei (hsub hx))
      have hk := (Finset.mem_filter.mp hx).2
      change g x = b at hk
      rw [← hk]
      change (2 ^ Nat.log 2 (I x).card ≤ _ ∧ _ ≤ 2*2^Nat.log 2 (I x).card) ∧
        (2 ^ Nat.log 2 (E x).card ≤ _ ∧ _ ≤ 2*2^Nat.log 2 (E x).card)
      exact ⟨⟨Nat.pow_log_le_self _ hipos,by simpa [pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) (I x).card).le⟩,
        ⟨Nat.pow_log_le_self _ hepos,by simpa [pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) (E x).card).le⟩⟩
    have h₁ := (hbounds h₀).1
    have hr₀ := hr _ (hsub h₀)
    have hrT : 2*T ≤ 2^b.1 := by omega
    have hsingle := clipped_bin_bound (V b) L a v I E n (2^b.1) T (2^b.2)
      (by positivity) (h₁.1.trans hr₀.2) hrT hN (fun _ hx ↦ (hbounds hx).1) (fun _ hx ↦ (hbounds hx).2.1)
      (fun x hx ↦ hE x (hsub hx)) (fun x hx ↦ hI x (hsub hx)) (fun x hx ↦ hInc x (hsub hx))
      (fun l hl l' hl' x hx y hy ↦ huniq l hl l' hl' x (hsub hx) y (hsub hy))
      (fun x hx ↦ hclip x (hsub hx))
    calc
      _ ≤ ∑ _x ∈ V b, 2*(2^b.2) := Finset.sum_le_sum fun _ hx ↦ (hbounds hx).2.2
      _ = 2*((V b).card*(2^b.2)) := by simp; ring
      _ ≤ 2*(40000*n^3) := Nat.mul_le_mul_left _ hsingle
      _ = _ := by ring
  calc
    _ = ∑ x ∈ Y, (E x).card := (Finset.sum_filter_ne_zero ..).symm
    _ = ∑ b ∈ B, ∑ x ∈ V b, (E x).card := (Finset.sum_fiberwise_of_maps_to hkey _).symm
    _ ≤ ∑ _b ∈ B, 80000*n^3 := Finset.sum_le_sum fun _ _ ↦ hbin
    _ = _ := by simp [B]

end Erdos1083.RichLineBins
