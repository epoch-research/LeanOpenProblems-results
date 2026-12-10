import Submission.Graph.UpperTransferAuxiliary

/-! Finite-host density estimates and the real-power threshold for upper transfer. -/
namespace Erdos571Proof
namespace UpperTransfer

open Function Finset SimpleGraph
open scoped Classical

/-- Total constant loss from positional layering and conflict selection. -/
def loss (k M : ℕ) : ℕ := (k + 3) ^ (k + 3) * conflictBound k M

lemma loss_pos {k M : ℕ} (hM : 1 ≤ M) : 0 < loss k M := by
  unfold loss conflictBound
  positivity

/-- A sufficiently large constant in `d ≥ C n^(1/a)` makes the required
strict density inequality hold, uniformly for all real `n ≥ 1`. -/
theorem density_threshold {a ε D b : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hD : 0 ≤ D) (hb : 1 ≤ b) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n d : ℝ, 1 ≤ n → C * n ^ (1 / a) ≤ d →
      b ≤ d ∧ D * n * d ^ r < ε * d ^ (a + r) := by
  let A : ℝ := D / ε + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := max b (A ^ (1 / a)) + 1
  have hbC : b ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hAC : A ^ (1 / a) ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hC : 0 < C := (zero_lt_one.trans_le hb).trans_le hbC
  refine ⟨C, hC, ?_⟩
  intro n d hn hd
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hn1 : 1 ≤ n ^ (1 / a) := Real.one_le_rpow hn (by positivity)
  have hCd : C ≤ d := by
    calc
      C = C * 1 := by ring
      _ ≤ C * n ^ (1 / a) := mul_le_mul_of_nonneg_left hn1 hC.le
      _ ≤ d := hd
  have hbd : b ≤ d := hbC.trans hCd
  have hd0 : 0 < d := hC.trans_le hCd
  have hbase : A ^ (1 / a) * n ^ (1 / a) ≤ d :=
    (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hn0.le _)).trans hd
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hA.le _)
    (Real.rpow_nonneg hn0.le _)) hbase ha.le
  have hae : (1 / a) * a = 1 := by field_simp
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hn0.le _),
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hn0.le, hae, Real.rpow_one, Real.rpow_one] at hpow
  have hεA : ε * A = D + ε := by dsimp [A]; field_simp
  have hstrict : D * n < ε * d ^ a := by
    calc
      D * n < (ε * A) * n := mul_lt_mul_of_pos_right (by rw [hεA]; exact lt_add_of_pos_right D hε) hn0
      _ = ε * (A * n) := by ring
      _ ≤ ε * d ^ a := mul_le_mul_of_nonneg_left hpow hε.le
  refine ⟨hbd, ?_⟩
  calc
    D * n * d ^ r < (ε * d ^ a) * d ^ r :=
      mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hd0 r)
    _ = ε * d ^ (a + r) := by rw [Real.rpow_add hd0]; ring

/-- The clean reservoir in a forbidden host satisfies the opposite density
inequality. This is the complete finite combinatorial transfer estimate. -/
theorem reservoir_bound {U : Type*} {J : SimpleGraph U}
    (hJ : J.Connected) (c : J.Coloring (Fin 2)) {k : ℕ} (hk : 1 ≤ k)
    {x C ε : ℝ} (hx : 0 ≤ x) (hC : 0 < C) (hε : 0 < ε)
    (hbound : ∀ m : ℕ, 0 < m → (extremalNumber m J : ℝ) ≤ C * (m : ℝ) ^ (1 + x))
    {K M n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ v, G.degree v ≤ K * d)
    (hfree : (B J c k).Free G) (hclean : HasCleanPaths G k d ε M) :
    ε * (d : ℝ) ^ (k + 2) ≤
      (loss k M : ℝ) * C * ((2 * K : ℕ) : ℝ) ^ (1 + x) * n * (d : ℝ) ^ (1 + x) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨P, hlower, hP⟩ := hclean
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hPpos : 0 < P.card := by
    have hpos : 0 < ε * (Fintype.card (Fin n) : ℝ) * (d : ℝ) ^ (k + 2) := by
      simp only [Fintype.card_fin]
      positivity
    exact_mod_cast hpos.trans_le hlower
  obtain ⟨f, u, v, T, hTP, hcount, hhubs, hlayers, hpair⟩ := packed_paths hk P hP
  have hTpos : 0 < T.card := by
    by_contra h
    have he : T.card = 0 := by omega
    rw [he, mul_zero] at hcount
    omega
  let Q : PackedFamily G k := ⟨hk, f, u, v, T, card_pos.mp hTpos, hhubs, hlayers, hpair⟩
  have hfreeAux : J.Free Q.graph := fun hc => hfree (Q.contains_lift hJ c hc)
  have hvertices : (Fintype.card Q.Vertex : ℝ) ≤ ((2 * K : ℕ) : ℝ) * (d : ℝ) := by
    have hv := Q.vertex_count hmax
    have hv' : Fintype.card Q.Vertex ≤ 2 * K * d := by simpa [Nat.mul_assoc] using hv
    exact_mod_cast hv'
  have hedges : (T.card : ℝ) ≤ C * (((2 * K : ℕ) : ℝ) * (d : ℝ)) ^ (1 + x) := by
    calc
      (T.card : ℝ) = (Q.graph.edgeFinset.card : ℝ) := by rw [Q.edge_count]
      _ ≤ (extremalNumber (Fintype.card Q.Vertex) J : ℝ) := by
        exact_mod_cast card_edgeFinset_le_extremalNumber hfreeAux
      _ ≤ C * (Fintype.card Q.Vertex : ℝ) ^ (1 + x) := hbound _ Q.vertex_count_pos
      _ ≤ C * (((2 * K : ℕ) : ℝ) * (d : ℝ)) ^ (1 + x) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hvertices
          (add_nonneg zero_le_one hx)) hC.le
  rw [Real.mul_rpow (Nat.cast_nonneg _) hd0.le] at hedges
  have hcount' : (P.card : ℝ) ≤ (loss k M : ℝ) * (n : ℝ) ^ 2 * (T.card : ℝ) := by
    have hc : P.card ≤ loss k M * n ^ 2 * T.card := by
      simpa only [Fintype.card_fin, loss, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcount
    exact_mod_cast hc
  have htot := hlower.trans (hcount'.trans
    (mul_le_mul_of_nonneg_left hedges (by positivity : 0 ≤ (loss k M : ℝ) * (n : ℝ) ^ 2)))
  simp only [Fintype.card_fin] at htot
  apply (mul_le_mul_iff_right₀ hn0).mp
  convert htot using 1 <;> ring

end UpperTransfer
end Erdos571Proof
