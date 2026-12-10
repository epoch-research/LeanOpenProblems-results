import Submission.D713RoutePools

/-! Obtaining a common heavy terminal supply for fixed routers. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section

def factor (k : ℕ) := 2*2^(2*k)

theorem split_many {P Z : Type*} [DecidableEq Z] (s : Finset P) (f : P → Finset Z) (k h : ℕ)
    (size : ∀ p ∈ s, (f p).card ≤ k)
    (loss : ∀ p ∈ s, 2*(s.filter (fun t ↦ ¬ Disjoint (f p) (f t))).card * factor k^h ≤ s.card) :
    ∃ a : Fin h → Finset P, (∀ i, a i ⊆ s ∧ s.card ≤ (a i).card * factor k^h) ∧
      ∀ i j, i ≠ j → ∀ p ∈ a i, ∀ t ∈ a j, Disjoint (f p) (f t) := by
  have hF : 1 ≤ factor k := by change 0 < 2*2^(2*k); positivity
  induction h generalizing s with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ h ih =>
    obtain ⟨a,b,ha,hb,ca,cb,sep⟩ := split_pool s f k size fun p hp ↦ (Nat.le_mul_of_pos_right _ (pow_pos hF _)).trans (loss p hp)
    change s.card ≤ factor k * b.card at cb
    have low (p) (hp : p ∈ b) : 2*(b.filter (fun t ↦ ¬ Disjoint (f p) (f t))).card * factor k^h ≤ b.card := by
      apply Nat.le_of_mul_le_mul_left _ hF
      calc factor k * _ ≤ factor k * (2*(s.filter (fun t ↦ ¬ Disjoint (f p) (f t))).card * factor k^h) := by gcongr
           _ = _ := by rw [pow_succ]; ring
           _ ≤ _ := (loss p (hb hp)).trans cb
    obtain ⟨b',bmem,bsep⟩ := ih b (fun p hp ↦ size _ (hb hp)) low
    refine ⟨Fin.cons a b',Fin.forall_fin_succ.mpr ⟨⟨ha,?_⟩,fun j ↦ ⟨(bmem j).1.trans hb,?_⟩⟩,?_⟩
    · change s.card ≤ a.card*factor k^(h+1); change s.card ≤ factor k*a.card at ca
      rw [pow_succ']; calc _ ≤ a.card*factor k := by simpa [mul_comm] using ca
                           _ ≤ _ := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ (pow_pos hF _)
    · calc s.card ≤ factor k*b.card := cb
           _ ≤ factor k*((b' j).card*factor k^h) := Nat.mul_le_mul_left _ (bmem j).2
           _ = _ := by rw [pow_succ]; simp [Fin.cons_succ]; ring
    · intro i j hij; cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · exact fun p hp t ht ↦ sep _ hp _ ((bmem _).1 ht)
      · exact fun p hp t ht ↦ (sep _ ht _ ((bmem _).1 hp)).symm
      · exact bsep _ _ (fun he ↦ hij (congrArg Fin.succ he))

variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z} {g A N D : ℝ}
namespace Core
variable (C : Core G g A N D) {q r h : ℕ}

def baseMass (A : ℝ) (r : ℕ) := (1/(16*A))^r
def eta (A : ℝ) (q r h : ℕ) := baseMass A r/(2*(factor (r*(q+1)):ℝ)^h)
def tau (g : ℝ) (r : ℕ) := ((1+g)^r)⁻¹
def coeff (g a : ℝ) (r : ℕ) := (1/growthConst g r a)^tau g r

set_option maxHeartbeats 200000 in
theorem pools (H : Local (G := G) l C.live q) {x} (hx : x ∈ C.live)
    (room : (r*(q+1)*(q+1):ℕ) ≤ D/(16*A))
    (many : 2*(factor (r*(q+1)):ℝ)^h*(r*(r*(q+1))*(q+1):ℕ) ≤ baseMass A r*D) :
    ∃ s : Fin h → Finset (Leg G x),
      (∀ i, s i ⊆ pool G C.live r x ∧ (∀ p ∈ s i, Valid l p.2) ∧ 2*eta A q r h*D^r ≤ (s i).card) ∧
      ∀ i j, i ≠ j → ∀ p ∈ s i, ∀ t ∈ s j, Disjoint (foot l p.2) (foot l t.2) := by
  let all := pool G C.live r x
  let s := all.filter (fun p ↦ Valid l p.2)
  have hd := C.Dpos
  have base := C.legal_mass H r hx ∅ (by simpa using room)
  simp only [disjoint_empty_right,and_true,avg,sum_boole,le_div_iff₀ (pow_pos hd r)] at base
  change baseMass A r * D^r ≤ s.card at base
  have fsize p (hp : p ∈ s) : (foot l p.2).card ≤ r*(q+1) := by
    obtain ⟨hl,hs⟩ := (mem_pool hx r).mp (mem_filter.mp hp).1; exact hl ▸ C.foot_size H hx hs
  have hf : 0 < (factor (r*(q+1)):ℝ) := by unfold factor; positivity
  have loss (p) (hp : p ∈ s) : 2*(s.filter (fun t ↦ ¬Disjoint (foot l p.2) (foot l t.2))).card * factor (r*(q+1))^h ≤ s.card := by
    let bad (t : Leg G x) := ¬ Disjoint (foot l t.2) (foot l p.2)
    have hit := C.hit_bound l H (foot l p.2) r hx
    simp only [avg,sum_boole] at hit
    have sub : s.filter (fun t ↦ ¬ Disjoint (foot l p.2) (foot l t.2)) ⊆ all.filter bad := by
      intro t ht; obtain ⟨ht,hn⟩ := mem_filter.mp ht; exact mem_filter.mpr ⟨(mem_filter.mp ht).1,fun hh ↦ hn hh.symm⟩
    have h₁ : (((all.filter bad).card:ℝ)/D^r)*D ≤ (r*(r*(q+1))*(q+1):ℕ) := by
      apply ((le_div_iff₀ hd).mp hit).trans; exact_mod_cast (by have := fsize p hp; nlinarith : r*((foot l p.2).card*(q+1)) ≤ r*(r*(q+1))*(q+1))
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(factor (r*(q+1)):ℝ)^h)).trans many
    have h₃ : 2*((all.filter bad).card:ℝ)*(factor (r*(q+1)):ℝ)^h ≤ s.card := by
      apply le_trans ?_ base; apply le_of_mul_le_mul_right _ hd
      have e := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hd.le r)
      rw [show 2*(factor (r*(q+1)):ℝ)^h*(((all.filter bad).card:ℝ)/D^r*D)*D^r = 2*((all.filter bad).card:ℝ)*(factor (r*(q+1)):ℝ)^h*D by field_simp] at e
      linarith only [e]
    have h₄ : 2*(all.filter bad).card*factor (r*(q+1))^h ≤ s.card := by exact_mod_cast h₃
    exact (Nat.mul_le_mul_right (factor (r*(q+1))^h) (Nat.mul_le_mul_left 2 (card_le_card sub))).trans h₄
  obtain ⟨a,ha,sep⟩ := split_many s (fun p ↦ foot l p.2) (r*(q+1)) h fsize loss
  refine ⟨a,fun i ↦ ⟨(ha i).1.trans (filter_subset ..),fun p hp ↦ (mem_filter.mp ((ha i).1 hp)).2,?_⟩,sep⟩
  have h₁ := base.trans ((Nat.cast_le (α := ℝ)).mpr (ha i).2)
  rw [Nat.cast_mul,Nat.cast_pow] at h₁
  rw [eta,show 2*(baseMass A r/(2*(factor (r*(q+1)):ℝ)^h))*D^r = baseMass A r*D^r/(factor (r*(q+1)):ℝ)^h by field_simp]
  exact (div_le_iff₀ (pow_pos hf h)).mpr h₁

/-- Bipartition sides each carry half the oriented volume. -/
theorem side_size (T : Finset V) (cross : ∀ x ∈ C.live, ∀ y ∈ row G C.live x, (x ∈ T ↔ y ∉ T)) :
    N/(4*A) ≤ (C.live.filter (· ∈ T)).card := by
  let B := C.live.filter (· ∈ T); let F := C.live \ B
  have hB : B ⊆ C.live := filter_subset ..
  have hrow (x) (hx : x ∈ F) : row G C.live x = row G B x := by
    ext y; have hx' := mem_sdiff.mp hx
    have hn : x ∉ T := fun hh ↦ hx'.2 (mem_filter.mpr ⟨hx'.1,hh⟩)
    simp only [row,B,mem_filter]; constructor
    · intro h; refine ⟨⟨h.1,?_⟩,h.2⟩; by_contra he; exact hn ((cross x hx'.1 y (mem_filter.mpr h)).mpr he)
    · tauto
  have hF : cut G F C.live = cut G F B := sum_congr rfl (fun x hx ↦ congrArg Finset.card (hrow x hx))
  have part : cut G F C.live + cut G B C.live = cut G C.live C.live := sum_sdiff hB
  have le : cut G F B ≤ cut G B C.live := (cut_comm G F B) ▸ cut_mono G Subset.rfl sdiff_subset
  have cap : (cut G B C.live:ℝ) ≤ B.card*D := by simpa [cut] using sum_le_sum (s := B) fun x hx ↦ (C.deg x (hB hx)).2
  have vol := C.volume
  have h' : (cut G C.live C.live:ℝ) ≤ 2*(cut G B C.live:ℝ) := by exact_mod_cast (by omega : cut G C.live C.live ≤ 2*cut G B C.live)
  apply le_of_mul_le_mul_right _ C.Dpos
  rw [show N/(4*A)*D = (N*D/(2*A))/2 by ring]; change _ ≤ (B.card:ℝ)*D; linarith only [vol,h',cap]

end Core
end
end D713.Route
