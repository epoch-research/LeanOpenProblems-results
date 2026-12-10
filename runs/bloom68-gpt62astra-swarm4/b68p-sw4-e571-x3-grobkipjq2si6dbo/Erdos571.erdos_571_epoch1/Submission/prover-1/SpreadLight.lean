import Submission.SpreadCounts
/-! A constant fraction of long simple paths have all short windows light. -/
namespace Erdos571.Spread
open Finset Heavy Function
open scoped Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
def AllLight {m : ℕ} (p : Seq W m) (k : ℕ) (light : (j : ℕ) → Finset (Seq W j)) :=
  ∀ (o j : ℕ) (h : o+j ≤ m), 1 ≤ j → j ≤ k → Heavy.segment p o j h ∈ light j

noncomputable def goodPaths (G : SimpleGraph W) (m k : ℕ) (light : (j : ℕ) → Finset (Seq W j)) :=
  (paths G m).filter (fun p ↦ AllLight p k light)

/-- Number of an individual bad window is at most D^(m-j) times the bad j-paths. -/
private theorem bad_window {m o j D : ℕ} (h : o+j ≤ m) (L : Finset (Seq W j))
    (hD : ∀ v, G.degree v ≤ D) :
    ((paths G m).filter fun p ↦ Heavy.segment p o j h ∉ L).card ≤
     D^(m-j) * ((paths G j).filter fun q ↦ q ∉ L).card := by
  classical
  let P := (paths G m).filter fun p ↦ Heavy.segment p o j h ∉ L
  have h0 := count_segment_image h P (fun p hp ↦ (mem_paths.mp (mem_filter.mp hp).1).1) hD
  apply h0.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hf,hi⟩ := mem_paths.mp (mem_filter.mp hp).1
  apply mem_filter.mpr ⟨mem_paths.mpr ⟨?_,?_⟩,(mem_filter.mp hp).2⟩
  · intro i; exact hf ⟨o+i, by omega⟩
  · intro a b hab; apply Fin.ext; have := congrArg Fin.val (hi hab); simpa using this

def lossFactor (m K : ℕ) := 2 * 2^m * (m+1)^2 * (K+1)^m

/-- Denominator-free positive-density spread count with explicit loss factor. -/
theorem count_good {k m B d K : ℕ} (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*d)
    (hd : 2*m ≤ d) (lh : LightFamilies G k (K*d) B (lossFactor m K)) :
    ∃ light : (j : ℕ) → Finset (Seq W j),
      (∀ {j}, 1 ≤ j → j ≤ k → ∀ a b : W,
        ((light j).filter fun p ↦ p 0 = a ∧ p (Fin.last j) = b).card ≤ B) ∧
      Fintype.card W * d^m ≤ 2^(m+1) * (goodPaths G m k light).card := by
  classical
  obtain ⟨light,hfiber,hex⟩ := lh
  refine ⟨light,hfiber,?_⟩
  let N := Fintype.card W
  let D := K*d
  let Z := (paths G m).filter fun p ↦ ¬ AllLight p k light
  let L := lossFactor m K
  let bad (a : Fin (m+1) × Fin (m+1)) : Finset (Seq W m) :=
    if hh : a.1.val + a.2.val ≤ m ∧ 1 ≤ a.2.val ∧ a.2.val ≤ k then
      (paths G m).filter fun p ↦ Heavy.segment p a.1.val a.2.val hh.1 ∉ light a.2.val else ∅
  have bnd (a : Fin (m+1) × Fin (m+1)) : L * (bad a).card ≤ N * D^m := by
    dsimp only [bad]; split_ifs with hh
    · have he := hex hh.2.1 hh.2.2
      have he' : L * ((paths G a.2.val).filter fun q ↦ q ∉ light a.2.val).card ≤ N * D^a.2.val := by
        simpa [paths,filter_filter,and_assoc,L,N,D] using he
      have hbad := bad_window hh.1 (light a.2.val) hmax
      have hpow := Nat.pow_sub_mul_pow D (show a.2.val ≤ m by omega)
      calc
        _ ≤ L*(D^(m-a.2.val)*_) := Nat.mul_le_mul_left L hbad
        _ = D^(m-a.2.val)*(L*_) := by ring
        _ ≤ D^(m-a.2.val)*(N*D^a.2.val) := Nat.mul_le_mul_left _ he'
        _ = _ := by rw [← mul_assoc, mul_comm _ N, mul_assoc, hpow]
    · simp
  have hZ : Z ⊆ univ.biUnion bad := by
    intro p hp; obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    unfold AllLight at hp₂
    push Not at hp₂
    obtain ⟨o,j,hh,hj,hk,hbad⟩ := hp₂
    apply mem_biUnion.mpr ⟨(⟨o,by omega⟩,⟨j,by omega⟩),mem_univ _,?_⟩
    simpa [bad,hh,hj,hk,hp₁] using hbad
  have hbadsum : L * Z.card ≤ (m+1)^2 * (N*D^m) := calc
    _ ≤ L * (∑ a, (bad a).card) := Nat.mul_le_mul_left _ ((card_le_card hZ).trans card_biUnion_le)
    _ = ∑ a, L * (bad a).card := mul_sum ..
    _ ≤ _ := by simpa [pow_two] using (sum_le_card_nsmul univ (fun a ↦ L * (bad a).card) (N*D^m) fun a _ ↦ bnd a)
  have hpaths := count_paths_lower (q := d-m) (m := m) (d := d) (by omega) hmin
  have hmul : d^m ≤ 2^m*(d-m)^m := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) m
  have hpathlb : N * d^m ≤ 2^m*(paths G m).card := by
    calc _ ≤ N*(2^m*(d-m)^m) := Nat.mul_le_mul_left _ hmul
         _ = 2^m*(N*(d-m)^m) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ hpaths
  have hsplit : Z.card + (goodPaths G m k light).card = (paths G m).card := by
    simpa [Z,goodPaths] using (card_filter_add_card_filter_not (s := paths G m) (fun p ↦ ¬ AllLight p k light))
  let A := (m+1)^2 * (K+1)^m
  have hpos : 0 < A := by dsimp [A]; positivity
  have hsmall : A * (2*2^m*Z.card) ≤ A*(N*d^m) := calc
    _ = L * Z.card := by dsimp [A,L,lossFactor]; ring
    _ ≤ _ := hbadsum
    _ ≤ A * (N*d^m) := by
      dsimp [A,D]; rw [mul_pow]; have hpow := Nat.pow_le_pow_left (Nat.le_succ K) m
      nlinarith [Nat.mul_le_mul_left ((m+1)^2*N*d^m) hpow]
  have hh := Nat.le_of_mul_le_mul_left hsmall hpos
  change N * d^m ≤ _
  rw [← hsplit] at hpathlb; rw [pow_succ]; nlinarith
end Erdos571.Spread
