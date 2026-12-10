import Submission.Proof.Owners128
import Submission.Proof.Short127

/-! # One fixed schedule for the ordinary and planted matched-column tests -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126
noncomputable section

abbrev v₀ : ℝ := 47/100
abbrev w₀ : ℝ := 48/100
abbrev u₀ : ℝ := 24/100

structure Params where
  A : ℝ
  b : ℝ
  α : ℝ
  r : ℕ
  s : ℕ
  M : ℝ

abbrev Params.B (s : Params) := (2:ℝ)^s.s
abbrev Params.e (s : Params) := Short127.exponent s.b 0 s.A
abbrev Params.J (s : Params) := 21*s.e

structure Ready (s : Params) : Prop where
  height : 10≤ s.A
  win : 6*s.A+5<s.b
  floorExp : 3*s.A+4≤ s.α
  slotGap : s.b+1<s.α
  rank : 0<s.r
  many : 500*s.b≤ s.r
  width : 80*(s.r:ℝ)≤ s.s*log 2
  span : s.α*s.B≤ s.M
  sep : s.α≤ s.M
  grid : 4*s.A+s.b<s.M
  targets : 100*s.b+10<s.M
  price : ((20*s.e:ℕ):ℝ)≤ s.M

/-- The deletion threshold `m₀` is fixed first. The gain aperture can be
increased in inverse proportion to the requested full defect mass. -/
theorem make_params {K ε : ℝ} (hK : 0≤K) (ep : 0<ε) (m₀ : ℝ) :
    ∃ s : Params, Ready s ∧ m₀≤ s.α ∧ m₀≤ s.M ∧ K+12 ≤ ε*s.A/2048 := by
  obtain ⟨A,b,α,_,r,_,_,ha,amp,win,af,ag,_,_,rp,many,_⟩ := Owners128.schedule hK (show 0<ε/4 by positivity)
  let a := max m₀ α
  let k := ⌈80*(r:ℝ)/log 2⌉₊
  let e := Short127.exponent b 0 A
  let M := 1+max (max (a*(2:ℝ)^k) a) (max (max (4*A+b) (100*b+10)) ((20*e:ℕ):ℝ))
  have al : α≤a := le_max_right ..
  have l := le_max_left (max (a*(2:ℝ)^k) a) (max (max (4*A+b) (100*b+10)) ((20*e:ℕ):ℝ))
  have u := le_max_right (max (a*(2:ℝ)^k) a) (max (max (4*A+b) (100*b+10)) ((20*e:ℕ):ℝ))
  have s₁ : a*(2:ℝ)^k ≤ M := by dsimp only [M]; linarith only [l,le_max_left (a*(2:ℝ)^k) a]
  have s₂ : a ≤ M := by dsimp only [M]; linarith only [l,le_max_right (a*(2:ℝ)^k) a]
  have c := (le_max_left (max (4*A+b) (100*b+10)) ((20*e:ℕ):ℝ)).trans u
  refine ⟨⟨A,b,a,r,k,M⟩,⟨ha,win,af.trans al,ag.trans_le al,rp,many,?_,s₁,s₂,?_,?_,?_⟩,
    le_max_left ..,(le_max_left ..).trans s₂,?_⟩
  · exact (div_le_iff₀ (log_pos one_lt_two)).mp (Nat.le_ceil _)
  · change 4*A+b<M; dsimp only [M]; linarith only [c,le_max_left (4*A+b) (100*b+10)]
  · change 100*b+10<M; dsimp only [M]; linarith only [c,le_max_right (4*A+b) (100*b+10)]
  · change ((20*e:ℕ):ℝ)≤M; dsimp only [M]; linarith only [u,le_max_right (max (4*A+b) (100*b+10)) ((20*e:ℕ):ℝ)]
  · change K+12≤ε*A/2048; linarith only [amp]

end
end Erdos970.Research.Coherent128
