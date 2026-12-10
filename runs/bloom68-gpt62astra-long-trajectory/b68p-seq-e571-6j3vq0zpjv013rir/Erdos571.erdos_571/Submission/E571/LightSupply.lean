import Submission.E571.LightCount
import Submission.E571.LightGood

/-! Union bound for all bad subwindows, with uniform integral loss factors. -/
namespace E571.Light
open Finset SimpleGraph Function
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def Clean (f : ℕ → ℕ) (k : ℕ) (p : PathN G (k+2)) :=
  ∀ i a (hi : a+i ≤ k+2), 0 < i → i ≤ k → p.sub a i hi ∈ good G f i

open scoped Classical in
noncomputable def clean (G : SimpleGraph V) (f : ℕ → ℕ) (k : ℕ) := univ.filter (Clean (G := G) f k)

def pathLoss (k K : ℕ) := 2*(2*K)^(k+2)
private def tolerance (k K : ℕ) := pathLoss k K * ((k+3)*(k+1))

variable [DecidableRel G.Adj]

private lemma clean_many {k K D : ℕ} {f : ℕ → ℕ} (hf : 1 ≤ f 1)
    (hd : ∀ x, G.degree x ≤ D ∧ D ≤ K * G.degree x) (hD : 2*K*(k+3) ≤ D)
    (hb : ∀ i, 2 ≤ i → i ≤ k → tolerance k K * (bad G f i).card ≤ Fintype.card V * D^i) :
    Fintype.card V * D^(k+2) ≤ pathLoss k K * (clean G f k).card := by
  classical
  let N := k+2
  let m := tolerance k K
  let n := Fintype.card V
  let T := (univ : Finset (PathN G N))
  let I := range (N+1) ×ˢ range (k+1)
  let B (u : ℕ × ℕ) := T.filter fun p => ∃ h : u.1+u.2 ≤ N, 2 ≤ u.2 ∧ u.2 ≤ k ∧ p.sub u.1 u.2 h ∈ bad G f u.2
  have bound (u : ℕ × ℕ) (_ : u ∈ I) : m * (B u).card ≤ n * D^N := by
    by_cases hn : (B u).Nonempty
    · obtain ⟨p,hp⟩ := hn
      obtain ⟨h,hi,hk,_⟩ := (mem_filter.mp hp).2
      have hc := count_extensions h (fun x => (hd x).1) (bad G f u.2) (B u) (by
        intro r hr; obtain ⟨_,_,_,hm⟩ := (mem_filter.mp hr).2; exact hm)
      calc
        m*(B u).card ≤ m*(D^(N-u.2)*(bad G f u.2).card) := Nat.mul_le_mul_left _ hc
        _ = D^(N-u.2)*(m*(bad G f u.2).card) := by ring
        _ ≤ D^(N-u.2)*(n*D^u.2) := Nat.mul_le_mul_left _ (hb _ hi hk)
        _ = n*(D^(N-u.2)*D^u.2) := by ring
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  let Z := T \ clean G f k
  have subZ : Z ⊆ I.biUnion B := by
    intro p hp; by_contra hn
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr; refine ⟨mem_univ _,all_good_of_no_bad G f p hf ?_⟩
    intro a i h hi hik hbad; apply hn
    exact mem_biUnion.mpr ⟨(a,i),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      mem_filter.mpr ⟨mem_univ _,h,hi,hik,hbad⟩⟩
  have zle := (card_le_card subZ).trans card_biUnion_le
  have he := sum_le_sum bound
  rw [← mul_sum, sum_const,nsmul_eq_mul] at he
  have hscale : 0 < I.card := by simp [I,N]
  have hz : pathLoss k K * Z.card ≤ n*D^N := by
    apply Nat.le_of_mul_le_mul_left (c := I.card) _ hscale
    calc I.card * (pathLoss k K * Z.card) = m*Z.card := by simp [I,N,m,tolerance]; ring
         _ ≤ _ := (Nat.mul_le_mul_left m zle).trans he
  have hpath := count_paths (fun x => (hd x).2) hD
  have ht : T.card ≤ Z.card + (clean G f k).card := card_le_card_sdiff_add_card
  change n * D^N ≤ (2*K)^N * Fintype.card (PathN G N) at hpath
  have htc : T.card = Fintype.card (PathN G N) := card_univ
  rw [← htc] at hpath
  change 2*(2*K)^N * Z.card ≤ n*D^N at hz
  change n*D^N ≤ 2*(2*K)^N * (clean G f k).card
  nlinarith only [hz, hpath.trans (Nat.mul_le_mul_left ((2*K)^N) ht)]

/-- The degree threshold and multiplicities in the light alternative are
independent of the host and its order. This includes `k=1`. -/
theorem clean_supply {P : Pattern} {k K : ℕ} (hh : HeavyStep P k) (hK : 1 ≤ K) :
    ∃ (f : ℕ → ℕ) (D₀ : ℕ), Monotone f ∧ f 1 = 1 ∧ ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), D₀ ≤ D →
      (∀ x, G.degree x ≤ D ∧ D ≤ K * G.degree x) → ¬ Nonempty (Layout P k G) →
      Fintype.card V * D^(k+2) ≤ pathLoss k K * (clean G f k).card := by
  obtain ⟨f,d,hf,h1,h⟩ := thresholds (m := tolerance k K) hh (by change 0 < tolerance k K; unfold tolerance pathLoss; have : 0 < K := hK; positivity)
  refine ⟨f,max d (2*K*(k+3)),hf,h1,?_⟩
  intro V _ _ G _ D hD hd hn
  exact clean_many h1.ge hd ((le_max_right ..).trans hD) fun i hi hk =>
    (h i hi hk V G D ((le_max_left ..).trans hD) (fun x => (hd x).1) hn (adm G f i) (adm_bound G f hf i)).le

end E571.Light
