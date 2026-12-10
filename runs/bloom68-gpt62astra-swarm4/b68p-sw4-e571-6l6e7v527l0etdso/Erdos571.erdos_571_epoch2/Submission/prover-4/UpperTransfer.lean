import Submission.LightColor
import Submission.LightPacking
import Submission.LightAux
import Submission.UpperReg

/-! The anchored-subdivision upper transfer: extract a dense auxiliary graph with
one globally compatible representative for every edge, and apply the old bound. -/

namespace Erdos571.Anchor
open SimpleGraph

/-- The quantitative estimate in the light case. -/
private theorem scale_light (k K T d₀ : ℕ) (x C : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hx1 : x < 1)
    (hK : 0<K) (hT : 0<T) (hC : 0<C) :
    ∃ B : ℝ, 0<B ∧ ∀ (n d e v : ℕ), 0<n →
      B * (n:ℝ) ^ (1 / ((k:ℝ) + 1 - x)) ≤ d →
      d₀ ≤ d ∧ (d^(k+2) ≤ T*n*e → v ≤ 2*K*d → C*(v:ℝ)^(1+x) < e) := by
  let s : ℝ := (k:ℝ) + 1 - x
  let F : ℝ := C * (2 * (K:ℝ))^(1+x)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : 1 ≤ s := by dsimp [s]; linarith
  have hs : 0 < s := by positivity
  have ht' : (0:ℝ)<T := by exact_mod_cast hT
  have hF : 0 < F := by dsimp [F]; positivity
  let B : ℝ := d₀ + (T:ℝ) * F + 2
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith only [Nat.cast_nonneg (α:=ℝ) d₀, mul_pos ht' hF]
  have hB : 0 < B := by positivity
  refine ⟨B, hB, ?_⟩
  intro n d e v hn hdist
  change B * (n:ℝ) ^ (1/s) ≤ d at hdist
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by positivity
  have hBd : B ≤ d := (le_mul_of_one_le_right hB.le (Real.one_le_rpow hn' (by positivity))).trans hdist
  have hd : (0:ℝ) < d := hB.trans_le hBd
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (d₀:ℝ) ≤ d from le_trans (by dsimp [B]; nlinarith only [mul_pos ht' hF]) hBd)
  intro he hv
  have hscale : ((T:ℝ)*F) * n < (d:ℝ)^s := calc
    _ < B * n := mul_lt_mul_of_pos_right (by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) d₀]) hn0
    _ ≤ B^s * n := by gcongr; simpa using Real.rpow_le_rpow_of_exponent_le hB1 hs1
    _ = (B * (n:ℝ) ^ (1/s)) ^ s := by
      rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul hn0.le, one_div,
          inv_mul_cancel₀ hs.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hdist hs.le
  have htotal : (d:ℝ)^s * (d:ℝ)^(1+x) = (d:ℝ)^(k+2) := by
    rw [← Real.rpow_add hd, ← Real.rpow_natCast]; congr 1; dsimp [s]; push_cast; ring
  have he' : (d:ℝ)^(k+2) ≤ (T:ℝ)*n*e := by exact_mod_cast he
  have threshold : F*(d:ℝ)^(1+x) < e := by
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ (T:ℝ)*n by positivity)
    calc (T:ℝ)*n*(F*(d:ℝ)^(1+x)) = (T*F*n)*(d:ℝ)^(1+x) := by ring
         _ < (d:ℝ)^s * (d:ℝ)^(1+x) := mul_lt_mul_of_pos_right hscale (by positivity)
         _ ≤ _ := htotal.trans_le he'
  refine lt_of_le_of_lt ?_ threshold
  dsimp [F]
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ 2*(K:ℝ)) hd.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hv) (by positivity)) hC.le

/-- Upper transfer, with graph-independent parameters for the patch/light dichotomy and
heavy patch routing.  `consume` only has to embed `J` when an old `Q` is supported by
an auxiliary `PackedRoutes`, so it need not depend on the walk-counting proof. -/
theorem upper_transform_core {W U : Type} [Fintype W] (Q : SimpleGraph W) (J : SimpleGraph U)
    (k : ℕ) (x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hx1 : x < 1)
    (base : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n Q : ℝ) ≤ C * (n:ℝ) ^ (1+x))
    (consume : ∀ {V : Type} (G : SimpleGraph V) (z w : V) (P : Finset (Seq V (k+2))),
      PackedRoutes G k z w P → Q ⊑ auxGraph P → J ⊑ G)
    (hpatch : ∃ m : ℕ, ∀ {V : Type} (G : SimpleGraph V), Patch G k (Fintype.card W) m →
      ∃ (z w : V) (P : Finset (Seq V (k+2))), PackedRoutes G k z w P ∧ Q ⊑ auxGraph P)
    (hbatch : ∀ m K : ℕ, 0 < K → ∃ c L d₀ : ℕ, 0 < c ∧ 0 < L ∧ 0 < d₀ ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
        Patch G k (Fintype.card W) m ∨ ∃ P : Finset (Seq V (k+2)),
          LightBatch G k L P ∧ Fintype.card V * d^(k+2) ≤ c*P.card) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n J : ℝ) ≤
      C*(n:ℝ) ^ (1 + 1 / ((k:ℝ) + 1 - x)) := by
  rcases base with ⟨C,hC,bound⟩
  rcases hpatch with ⟨m,heavy⟩
  refine upper_of_almostRegular.{0,0} J _ (by exact div_pos one_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k])) ?_
  intro K hK
  obtain ⟨c,L,d₀,hc,_,_,hb⟩ := hbatch m K hK
  obtain ⟨c₁,hc₁,hfix⟩ := light_fix_anchors.{0} k
  obtain ⟨c₂,hc₂,hpack⟩ := pack_light_routes.{0} k L hk
  let T := c*c₁*c₂
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨B,hB,hscale⟩ := scale_light k K T d₀ x C hk hx hx1 hK hT hC
  refine ⟨B,hB,?_⟩
  intro V _ _ G _ hm hM
  let d := G.minDegree
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hd : d₀ ≤ d := (hscale n d 0 0 hn hm).1
  have hdeg : ∀ v, G.degree v ≤ K*d := fun v => (G.degree_le_maxDegree v).trans hM
  rcases hb G d hd G.minDegree_le_degree hdeg with h | ⟨P,hP,mass⟩
  · obtain ⟨z,w,P,hP,embed⟩ := heavy G h
    exact consume G z w P hP embed
  obtain ⟨z,w,U,_,hU,sep,ends,size⟩ := hfix G L P hP
  obtain ⟨S,_,pack,size'⟩ := hpack G z w U hU sep ends
  apply consume G z w S pack
  apply contains_of_bound bound
  rw [pack.card_auxGraph_edgeFinset]
  apply (hscale n d S.card _ hn hm).2 _ (by simpa only [Nat.mul_assoc] using pack.card_auxVertex_le hdeg)
  refine Nat.le_of_mul_le_mul_left (c := n) (mass.trans ?_) hn
  calc
    c*P.card ≤ c*(c₁*n^2*U.card) := Nat.mul_le_mul_left _ size
    _ ≤ c*(c₁*n^2*(c₂*S.card)) := by gcongr
    _ = n*(T*n*S.card) := by dsimp only [T]; ring

end Erdos571.Anchor
