import Submission.Proof.MinorExtractBlock
import Submission.Proof.MinorExtractOrdinary

/-! # Hereditary extraction on the chosen `p–q` side
There are two independent prices: a density-dependent sparsity multiplier
for ordinary two-carrier cells, and an **absolute** height multiplier.
Only the former enters the size threshold. -/
namespace MinorExtract
noncomputable section
open MixedMinor Audit104.FollowForce Audit104.FollowLocal Finset
open scoped Classical
universe u v w w'
variable {I E F k : Type*} [Field F] [CharZero F] [Field k] [Algebra k F]
  [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Inverse common-row fraction for four columns. -/
def peelDen (B : ℕ) := (16*B)^5
/-- Ask `PoorCarriers` for this ONE multiplier after choosing the density. -/
def wallMult (B : ℕ) := 2*B*(peelDen B)^2

def Ordinary.Matched {D : Frame I E F} (O : Ordinary D) :=
  Generic (tuple (split ∘ O.pos) (split ∘ O.key)) (tuple (pairPt ∘ D.pin) (pairPt ∘ D.site))

/-- All numbered labels and actual cells of the fixed-size good witness,
before applying the height theorem. -/
def HasMinor (r c : E → I) (G : Finset E) (p : I → Point F) (s : E → Point F) :=
  ∃ Z : Cells r c G, Good (pairPt ∘ p ∘ Z.r) (pairPt ∘ p ∘ Z.a) (Z.turn (pairPt ∘ p) (pairPt ∘ s))

/-- Side-hereditary selection, available without any height/curve assumptions. -/
theorem extract_minor {B price : ℕ} {D : Frame I E F} (O : Ordinary D) (gen : O.Matched)
    (G : Finset E) (bp : 0 < B) (large : 64*B ≤ D.n)
    (dense : D.n^2 ≤ B*G.card) (wall : HeightCalibrate.WallPrice (Carried O.pos 128) D.T.p D.T.q G price)
    (small : wallMult B * price ≤ D.n^2) :
    HasMinor D.T.p D.T.q G D.pin D.site ∨ HasMinor D.T.q D.T.p G D.pin D.site := by
  have chooseSide {r c : E → I} (H : Common r c G (Carried O.pos 128) D.n B (peelDen B) 4)
      (inc : ∀ e, c e ∈ D.pool) (physical : ∀ e, dist (O.key e) (O.pos (r e)) = 1 ∧ dist (O.key e) (O.pos (c e)) = 1)
      (bars : ∀ e, Bar (D.pin (r e)) (D.site e) ∧ Bar (D.pin (c e)) (D.site e)) :
      HasMinor r c G D.pin D.site := by
    have nr : H.rows.Nonempty := card_pos.mp (by by_contra! hh; have m := H.many; rw [Nat.le_zero.mp hh,mul_zero] at m; omega)
    obtain ⟨i,hi⟩ := nr
    have ac : H.cols ⊆ D.pool := by intro j hj; obtain ⟨e,_,_,eq⟩ := H.adj i hi j hj; exact eq ▸ inc e
    exact witness O.pos O.key (pairPt ∘ D.pin) (pairPt ∘ D.site) H le_rfl (O.pins.mono ac)
      (fun e _ => physical e) (fun e _ => bars e) gen
  have out := diffuse_common (s := 4) (L := peelDen B) D.pool D.T.p D.T.q G _ D.T.pq_inj
    (fun e _ => ⟨D.p_in e,D.q_in e⟩) wall bp (by change 16*B*4 ≤ D.n; omega) dense small
  rcases out with h|h <;> obtain ⟨C⟩ := h
  · exact Or.inl (chooseSide C D.q_in (fun e => ⟨O.p_unit e,O.q_unit e⟩) fun e => ⟨D.bars.hub e,D.bars.left e⟩)
  · exact Or.inr (chooseSide C D.p_in (fun e => ⟨O.q_unit e,O.p_unit e⟩) fun e => ⟨D.bars.left e,D.bars.hub e⟩)

/-- A finite, site-counted form with the explicit density threshold, supplied
in the orientation of `D.T.p,D.T.q` even when the rows were extracted on `q`.
Every edge of the returned block is an original member of `G`. -/
theorem extract_corner {B K price : ℕ} {D : Frame I E F} (O : Ordinary D) (gen : O.Matched)
    (cost : FixedPrice k F K) (G : Finset E) (bp : 0 < B) (large : 64*B ≤ D.n)
    (dense : D.n^2 ≤ B*G.card) (wall : HeightCalibrate.WallPrice (Carried O.pos 128) D.T.p D.T.q G price)
    (small : wallMult B * price ≤ D.n^2) :
    ∃ H : Block D.T.p D.T.q G, H.maxDist k D.pin ≤ K * univ.sup (fun ij : H.rows × H.cols =>
      Audit104.Height.height k (H.cross (sideRatio D.T.p D.T.q D.pin D.site) ij.1 H.i₀ ij.2 H.j₀)) := by
  rcases extract_minor O gen G bp large dense wall small with h|h <;> obtain ⟨Z,hg⟩ := h
  · exact ⟨Z.block,Z.height_corner cost D.pin D.site hg⟩
  · have h := Z.height_corner cost D.pin D.site hg
    exact ⟨transpose Z.block,(transpose_dist Z.block k D.pin).le.trans (h.trans (Nat.mul_le_mul_left _ (transpose_corner Z.block D.pin D.site)))⟩

/-- The density floor for the sublists is `ε/2`, not `ε`. -/
def densityDen (ε : ℝ) := ⌈2/ε⌉₊

theorem densityDen_pos {ε : ℝ} (he : 0 < ε) : 0 < densityDen ε := Nat.ceil_pos.mpr (by positivity)

theorem sublist_dense {ε : ℝ} (he : 0 < ε) {n m : ℕ} (h : ε/2*(n:ℝ)^2 ≤ m) : n^2 ≤ densityDen ε*m := by
  have factor : 1 ≤ (densityDen ε:ℝ)*(ε/2) := by
    have hh := (div_le_iff₀ he).mp (Nat.le_ceil (2/ε)); dsimp only [densityDen]; linarith
  have bound := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (densityDen ε))
  exact_mod_cast (calc (n:ℝ)^2 = 1*(n:ℝ)^2 := (one_mul _).symm
                       _ ≤ ((densityDen ε:ℝ)*(ε/2))*(n:ℝ)^2 := mul_le_mul_of_nonneg_right factor (sq_nonneg _)
                       _ ≤ (densityDen ε:ℝ)*m := by rwa [mul_assoc])

/-- The weakest finite price interface: only the chosen parent side, at the
actual positions. No bound for any other slot pair or other table is needed. -/
theorem rectangles_of_price [Fintype E] {K price : ℕ} {D : Frame I E F} (O : Ordinary D) (gen : O.Matched)
    (cost : FixedPrice k F K) {ε : ℝ} (he : 0 < ε) (hn : 64*densityDen ε ≤ D.n)
    (wall : HeightCalibrate.WallPrice (Carried O.pos 128) D.T.p D.T.q univ price)
    (small : wallMult (densityDen ε)*price ≤ D.n^2) : D.Rectangles k ε (K:ℝ) := by
  apply rectangleInput_of_corner _ _ _ _ (Nat.cast_nonneg K) D.T.pq_inj
  intro G h; rw [card_image_of_injective _ D.T.pq_inj] at h
  obtain ⟨Z,hZ⟩ := extract_corner O gen cost G (densityDen_pos he) hn (sublist_dense he h) (wall.mono (subset_univ _)) small
  exact ⟨Z,by exact_mod_cast hZ⟩

/-- Finite ready-to-use criterion. One ordinary price on the parent gives a
block in EVERY cheap/dense sublist, whether or not it was chosen by heights. -/
theorem rectangles_at [Fintype E] {K : ℕ} {D : Frame I E F} (O : Ordinary D) (gen : O.Matched)
    (cost : FixedPrice k F K) {ε : ℝ} (he : 0 < ε) (hn : 64*densityDen ε ≤ D.n)
    (poor : PoorAt 128 (wallMult (densityDen ε)) D.n (O.table univ)) : D.Rectangles k ε (K:ℝ) := by
  let B := densityDen ε; have bp := densityDen_pos he
  have lp : 0 < wallMult B := by dsimp only [wallMult,peelDen,B]; positivity
  apply rectangles_of_price O gen cost he hn (O.price Subset.rfl lp poor)
  change wallMult B * (D.n^2/wallMult B) ≤ D.n^2
  simpa only [mul_comm (wallMult B)] using Nat.div_mul_le_self (D.n^2) (wallMult B)

/-- **Absolute hereditary rigidity coefficient.** Both `K` and the threshold
are outside the quantifiers over fields, frames, ordinary readings and dense
sublists; only the threshold depends on the density and static estimate. -/
theorem rectangles : ∃ K : ℕ, 0 < K ∧ ∀ (_ : PoorCarriers 128) (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ (k : Type v) (F : Type u) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
      [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      {I : Type w} {E : Type w'} [Fintype E] (D : Frame I E F) (O : Ordinary D),
      N ≤ D.n → O.Matched → D.Rectangles k ε (K:ℝ) := by
  obtain ⟨K,kp,cost⟩ := absolute_price.{u,v}
  refine ⟨K,kp,?_⟩; intro poor ε he
  let B := densityDen ε; have bp := densityDen_pos he
  obtain ⟨m,hm⟩ := poor (wallMult B) (by dsimp only [wallMult,peelDen,B]; positivity)
  refine ⟨max m (64*B),?_⟩; intro k F _ _ _ _ _ _ _ _ _ I E _ D O hn gen
  apply rectangles_at O gen (cost k F) he ((le_max_right ..).trans hn)
  simpa only [Ordinary.pin_count] using hm (O.table univ) (by rw [O.pin_count]; exact (le_max_left ..).trans hn)

end
end MinorExtract
