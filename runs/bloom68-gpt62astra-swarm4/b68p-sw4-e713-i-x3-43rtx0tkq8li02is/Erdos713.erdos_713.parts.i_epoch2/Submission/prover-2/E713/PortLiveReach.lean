import Submission.E713.PortLiveWhole

/-! # Lower count of reachable pairs

We count each `a,b` only once in an `x,y` fiber. Excess multiplicity from
many possible `z` charges just the **one-coordinate** row tail at `a,x`.
-/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port.LiveProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def rowTail (G : SimpleGraph V) (s : ℕ) (a : V) : ℕ :=
  ∑ x ∈ univ.filter (fun x => a ≠ x ∧ s < C G a x), C G a x

theorem sum_rowTail (G : SimpleGraph V) (s : ℕ) : ∑ a, rowTail G s a = tailW G s := by
  simp only [rowTail,tailW,sum_filter,Fintype.sum_prod_type]

theorem tail_live {T k B : ℕ} (hB : ∀ v, (nearF G v T).card ≤ B) (s : ℕ) :
    (∑ p ∈ Live G T k, rowTail G s p.1) ≤ B*tailW G s := by
  classical
  let P := Live G T k
  have hf (a : V) : (P.filter fun p => p.1 = a).card ≤ B := by
    simpa using fst_bound (k := k) hB (Subset.refl P) {a}
  have hsum := sum_fiberwise_of_maps_to (g := Prod.fst) (s := P) (t := univ)
    (fun _ _ => mem_univ _) (fun p => rowTail G s p.1)
  rw [← hsum,← sum_rowTail,mul_sum]
  apply sum_le_sum
  intro a _
  calc
    _ = ∑ _ ∈ P.filter (fun p => p.1 = a), rowTail G s a :=
      sum_congr rfl fun p hp => congrArg (rowTail G s) (mem_filter.mp hp).2
    _ ≤ _ := by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (hf a)

theorem card_ports_le_degree (G : SimpleGraph V) (t : ℕ) (a b : V) :
    (ports G t a b).card ≤ G.degree a :=
  card_le_card (t := G.neighborFinset a) (fun _ hy => (G.mem_neighborFinset ..).mpr (ports_adj hy).1.symm)

/-- Exact per-pair per-primary incidence loss, with a real degree lower bound
on nonisolates and with the diagonal omitted from the wedge tail. -/
theorem root_row (G : SimpleGraph V) (s t : ℕ) (a b y : V) {lo hi : ℝ}
    (hreg : SemiRegular G lo hi) :
    (locs G t a b y).card*lo ≤ 2*hi + rowTail G s a + s*((roots G t a b y).card : ℝ) := by
  classical
  let Z := locs G t a b y
  let J (x : V) := Z.filter (G.Adj x)
  let R := roots G t a b y
  have inc := match_card_swap_le Z univ (fun z => G.neighborFinset z) J (by
    intro z hz x hx
    exact ⟨mem_univ _,mem_filter.mpr ⟨hz,((G.mem_neighborFinset ..).mp hx).symm⟩⟩)
  have hZ : Z.card ≤ G.degree a := (card_le_card sdiff_subset).trans (card_ports_le_degree ..)
  have hn : (∑ x, (J x).card) ≤ 2*Z.card + rowTail G s a + s*R.card := by
    let f (x : V) := if x = a then Z.card else 0
    let g (x : V) := if x = y then Z.card else 0
    let j (x : V) := if a ≠ x ∧ s < C G a x then C G a x else 0
    let r (x : V) := if x ∈ R then s else 0
    have hpoint (x : V) : (J x).card ≤ f x + g x + j x + r x := by
      have h₁ : (J x).card ≤ Z.card := card_filter_le Z (G.Adj x)
      have h₂ : (J x).card ≤ C G a x := card_le_card (t := matchCommon G a x) (fun z hz => by
        obtain ⟨hz,hxz⟩ := mem_filter.mp hz
        exact mem_matchCommon.mpr ⟨(ports_adj (mem_sdiff.mp hz).1).1.symm,hxz⟩)
      by_cases ha : x = a
      · simp only [f,if_pos ha]; omega
      by_cases hy : x = y
      · simp only [f,g,if_neg ha,if_pos hy,zero_add]; omega
      by_cases hc : s < C G a x
      · simp only [j,if_pos (And.intro (Ne.symm ha) hc)]; omega
      rcases (J x).eq_empty_or_nonempty with he|⟨z,hz⟩
      · simp [he]
      have hx : x ∈ R := mem_filter.mpr ⟨mem_univ _,hy,z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
      simp only [r,if_pos hx]; omega
    calc
      _ ≤ ∑ x, (f x + g x + j x + r x) := sum_le_sum fun x _ => hpoint x
      _ = _ := by
        simp only [sum_add_distrib,f,g,j,r,sum_ite_eq',mem_univ,if_true,← sum_filter,
          filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,rowTail,two_mul]
        ring
  have hloc (z : V) (hz : z ∈ Z) : lo ≤ (G.degree z : ℝ) :=
    (hreg.1 z).resolve_left ((G.degree_pos_iff_exists_adj _).mpr ⟨_,(ports_adj (mem_sdiff.mp hz).1).1⟩).ne'
  have hdeg : (∑ z ∈ Z, G.degree z) ≤ 2*Z.card + rowTail G s a + s*R.card := inc.trans hn
  have hr : (∑ z ∈ Z, (G.degree z : ℝ)) ≤ 2*(Z.card : ℝ) + rowTail G s a + s*(R.card : ℝ) := by exact_mod_cast hdeg
  have hzhi : (Z.card : ℝ) ≤ hi := (Nat.cast_le.mpr hZ).trans (hreg.2 _)
  calc
    _ = ∑ _ ∈ Z, lo := by simp [nsmul_eq_mul,Z]
    _ ≤ ∑ z ∈ Z, (G.degree z : ℝ) := sum_le_sum hloc
    _ ≤ _ := hr.trans (by linarith)

/-- Reindex reaches at the two endpoints. -/
theorem count_roots (G : SimpleGraph V) (T k t : ℕ) :
    (∑ p ∈ Live G T k, ∑ y ∈ ports G t p.1 p.2, (roots G t p.1 p.2 y).card) ≤
    ∑ q : V×V, (fiber G T k t q.1 q.2).card := by
  classical
  let I (p : V×V) := univ.filter (fun q : V×V => q.2 ∈ ports G t p.1 p.2 ∧ q.1 ∈ roots G t p.1 p.2 q.2)
  have hcard (p : V×V) : (I p).card = ∑ y ∈ ports G t p.1 p.2, (roots G t p.1 p.2 y).card := by
    have hY : univ.filter (· ∈ ports G t p.1 p.2) = ports G t p.1 p.2 := by ext; simp
    rw [card_filter,Fintype.sum_prod_type_right]
    conv_rhs => rw [← hY,sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : y ∈ ports G t p.1 p.2
    · simp [hy]
    · simp [hy]
  simp_rw [← hcard]
  apply match_card_swap_le (Live G T k) univ I
  exact fun p hp _ hq => ⟨mem_univ _,mem_filter.mpr ⟨hp,(mem_filter.mp hq).2⟩⟩

/-- Finite live-pair lower budget. `A` is a guaranteed number of choices both for
`y` and, after the extra close-set deletion, for `z`. -/
theorem lower {T k t B Q : ℕ} (s : ℕ) (hB : ∀ v, (nearF G v T).card ≤ B)
    (hQ : ∀ v, (close G t v).card ≤ Q) {lo hi A : ℝ} (hreg : SemiRegular G lo hi)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hA : A + 53*Q ≤ T) (hcoef : 2*hi ≤ A*lo) :
    (A*lo-2*hi)*A*(Live G T k).card ≤ hi*B*tailW G s +
      s * ∑ q : V×V, ((fiber G T k t q.1 q.2).card : ℝ) := by
  classical
  let P := Live G T k
  have loc {p : V×V} (hp : p ∈ P) : (A*lo-2*hi)*A ≤
      hi*rowTail G s p.1 + s* ∑ y ∈ ports G t p.1 p.2, ((roots G t p.1 p.2 y).card : ℝ) := by
    let Y := ports G t p.1 p.2
    have hj := many_ports G hQ p.1 p.2
    have hbase : T ≤ Y.card + 52*Q := (mem_live hp).2.1.trans hj
    have hbr : (T:ℝ) ≤ Y.card + 52*(Q:ℝ) := by exact_mod_cast hbase
    have hY : A ≤ Y.card := by linarith [Nat.cast_nonneg (α := ℝ) Q]
    have hZ (y : V) : A ≤ (locs G t p.1 p.2 y).card := by
      have h : Y.card ≤ (locs G t p.1 p.2 y).card + Q :=
        (card_le_card_sdiff_add_card (s := Y) (t := close G t y)).trans (Nat.add_le_add_left (hQ _) _)
      have hr : (Y.card : ℝ) ≤ (locs G t p.1 p.2 y).card + (Q:ℝ) := by exact_mod_cast h
      linarith
    have hh (y : V) : A*lo-2*hi ≤ rowTail G s p.1 + s*((roots G t p.1 p.2 y).card : ℝ) := by
      linarith [root_row G s t p.1 p.2 y hreg,mul_le_mul_of_nonneg_right (hZ y) hlo]
    have hhi' : (Y.card : ℝ) ≤ hi := (Nat.cast_le.mpr (card_ports_le_degree ..)).trans (hreg.2 _)
    calc
      _ ≤ (A*lo-2*hi)*Y.card := mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hcoef)
      _ = ∑ _ ∈ Y, (A*lo-2*hi) := by simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ Y, ((rowTail G s p.1 : ℝ) + s*((roots G t p.1 p.2 y).card : ℝ)) := sum_le_sum fun y _ => hh y
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right hhi' (Nat.cast_nonneg _)) le_rfl
  have htail : (∑ p ∈ P, (rowTail G s p.1 : ℝ)) ≤ B*(tailW G s : ℝ) := by exact_mod_cast tail_live hB s
  have hroot : (∑ p ∈ P, ∑ y ∈ ports G t p.1 p.2, ((roots G t p.1 p.2 y).card : ℝ)) ≤
      ∑ q : V×V, ((fiber G T k t q.1 q.2).card : ℝ) := by exact_mod_cast count_roots G T k t
  calc
    _ = ∑ _ ∈ P, (A*lo-2*hi)*A := by simp [P,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ P, (hi*rowTail G s p.1 + s* ∑ y ∈ ports G t p.1 p.2, ((roots G t p.1 p.2 y).card : ℝ)) :=
      sum_le_sum fun _ hp => loc hp
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,mul_assoc hi]
      exact add_le_add (mul_le_mul_of_nonneg_left htail hhi) (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _))

end E713.Port.LiveProof
