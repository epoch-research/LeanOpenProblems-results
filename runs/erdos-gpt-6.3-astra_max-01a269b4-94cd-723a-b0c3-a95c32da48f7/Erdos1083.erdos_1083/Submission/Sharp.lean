import Submission.Shot

/-! # Geometry of sharp projection ranks -/

namespace Erdos1083
open Module

variable {K I J : Type} [Field K] [CharZero K] [Fintype I] [Fintype J]
    {X Y : Plane I K} {B : LinearMap.BilinForm K (I → K)}
    {F : Subfield K} {x y : Finset K} {d a b : ℕ} {G : Subfield K}
    {z : I → K} {i p : ℕ}

/-- Above the maximal isotropic dimension, the two kinds of label give the same
bound: for a linear label the missing dimension is recovered by the quadratic
relation on the vector. -/
private lemma sharp_bound (h : Trial F B X Y x y d a b) {W : Plane I K}
    (hb : BOver G B) (hd : DefOver G W) (hz : z ∈ X) (hw : z ∈ W)
    (hr : rk G (vals z) = i + finrank K X) (hbig : d + 1 < finrank K W) :
    i + (d - a) + 2 ≤ finrank K W := by
  rcases h.left.cases with ⟨ix, ex⟩ | ⟨_, ex⟩
  · have hn : ¬IsoPlane B W := by
      intro hi
      have := iso_dim h.nd hi
      have := h.dim
      omega
    have := rank_quad hd hb h.sym hw (ix z hz z hz) hn
    omega
  · have := rank_vec hd hw
    omega

/-- The extremal rank forces a linear right label. At either type of sharp
bound, a rank drop of one gives a fixed hyperplane of the right plane. -/
theorem sharp [Uncountable K] (h : Trial F B X Y x y d a b) (q : Chart Y J)
    (hy : y = entries q.vec) (hY : 2 ≤ rk F y)
    (hc : Countable G) (hg : G ≤ F) (hcl : acl G = G) (hb : BOver G B)
    (hz : z ∈ X) (hno : z ∉ ann B (hull G Y)) (hr : rk G y = rk F y)
    (h1 : rk G (vals z) = p + i + finrank K X)
    (h2 : rk (adj G y) (vals z) = i + finrank K X) :
    i + 1 ≤ a + b ∧ (i + 1 = a + b → IsoPlane B Y) ∧
      ((p = 1 ∧ (i + 1 = a + b ∨ (i + 2 = a + b ∧ ¬IsoPlane B Y))) → ∃ H, Core F Y H) := by
  subst y
  have hdim := h.dim
  have had := h.ad
  have hbd := h.bd
  have hb₂ := h.hb
  have hsize := h.right.size
  have hzy : z ∈ ann B Y := h.edge z hz
  have bound : i + finrank K Y ≤ d + a := by
    have hann := ann_finrank h.nd Y
    have hb' := hb.mono (le_adj G (entries q.vec))
    have := sharp_bound h hb' ((q.defined G).ann hb') hz hzy h2 (by omega)
    omega
  have iso (hi : i + 1 = a + b) : IsoPlane B Y := by
    by_contra hn
    have := (h.right.quad hn).2
    omega
  refine ⟨by omega, iso, ?_⟩
  rintro ⟨hp, hi⟩
  have tight : i + finrank K Y = d + a := by
    rcases hi with he | ⟨he, hn⟩
    · omega
    · have := (h.right.quad hn).2
      omega
  have hsmall : 2 * finrank K Y + 4 ≤ Fintype.card I ∨
      (2 * finrank K Y + 2 ≤ Fintype.card I ∧ finrank K (rad B Y) + 3 ≤ finrank K Y) := by
    rcases h.right.cases with ⟨_, ey⟩ | ⟨hyr, ey⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, hyr⟩
  have ht : rk G (vals z) + finrank K Y = Fintype.card I + 1 ∨
      (B z z = 0 ∧ rk G (vals z) + finrank K Y = Fintype.card I) := by
    rcases h.left.cases with ⟨ix, ex⟩ | ⟨_, ex⟩
    · exact .inr ⟨ix z hz z hz, by omega⟩
    · exact .inl (by omega)
  obtain ⟨H, hd, hle, he⟩ := core_of_tight hc hcl hb h.sym h.nd q hzy hno
    (by rwa [hr]) hsmall ht (by omega)
  exact ⟨H, hd.mono hg, hle, he⟩

/-- For two linear labels at the extremal rank, the fixed hyperplane of `Y`
contains every subspace of `X` defined over the same small field. -/
theorem sharp_le (h : Trial F B X Y x y d a b) (hg : G ≤ F) (hb : BOver G B) (hz : z ∈ X)
    (h1 : rk G (vals z) = p + i + finrank K X) (ix : IsoPlane B X) (iy : IsoPlane B Y)
    (hp : p = 1) (hi : i + 1 = a + b) (D : Plane I K) (hd : DefOver G D) (hd' : D ≤ Y)
    (U : Plane I K) (hu : DefOver G U) (hu' : U ≤ X)
    (hdr : finrank K D + 1 = finrank K Y) : U ≤ D := by
  have hdim := h.dim
  have had := h.ad
  have hbd := h.bd
  have hb₂ := h.hb
  have hD : Core F Y D := ⟨hd.mono hg, hd', hdr⟩
  have ex := h.left.null ix
  have ed := hD.2.2.trans (h.right.null iy)
  have hw : z ∈ ann B (D ⊔ U) := by
    rw [ann_sup]
    exact ⟨fun w hw => h.edge z hz w (hD.2.1 hw), fun w hw => ix z hz w (hu' hw)⟩
  have hdef := (hd.sup hu).ann hb
  have hbig := rank_vec hdef hw
  have bound := sharp_bound h hb hdef hz hw h1 (by omega)
  have hann := ann_finrank h.nd (D ⊔ U)
  have he : D = D ⊔ U := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  exact le_sup_right.trans he.ge

end Erdos1083
