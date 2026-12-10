import Submission.Upper.Interface
import Submission.Upper.Length.Paths

/-! Clean indexed paths and quantitative deletion of their shortest bad segments. -/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper
open Finset Function
open scoped Classical
namespace FPath
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

@[simp] theorem segment_segment (p : FPath G k) (a b c e : ℕ)
    (hab : a + b ≤ k) (hce : c + e ≤ b) :
    (p.segment a b hab).segment c e hce = p.segment (a + c) e (by omega) := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simp [segment, FWalk.segment, Nat.add_assoc]

/-- Every nonempty segment of length at most `ell` is good. -/
def Clean [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (ell : ℕ) (p : FPath G k) : Prop :=
  ∀ (a b : ℕ) (h : a + b ≤ k), 0 < b → b ≤ ell → Good C b (p.segment a b h)

/-- Minimal bad segments are genuinely admissible heavy paths, not merely
endpoint pairs with large multiplicity. Length one is excluded by `C 1 ≥ 1`. -/
theorem exists_heavy_segment [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (hC : 1 ≤ C 1) (ell : ℕ) (p : FPath G k)
    (hp : ¬ Clean C ell p) :
    ∃ a j, ∃ h : a + j ≤ k, 2 ≤ j ∧ j ≤ ell ∧ Heavy C j (p.segment a j h) := by
  classical
  simp only [Clean, not_forall] at hp
  obtain ⟨a, b, hab, hb, hbe, hbad⟩ := hp
  let P : ℕ → Prop := fun j => 0 < j ∧ j ≤ ell ∧
    ∃ a, ∃ h : a + j ≤ k, ¬ Good C j (p.segment a j h)
  have hex : ∃ j, P j := ⟨b, hb, hbe, a, hab, hbad⟩
  let j := Nat.find hex
  obtain ⟨hj, hje, a, ha, hbad⟩ := Nat.find_spec hex
  have hj2 : 2 ≤ j := by
    by_contra hn
    have he : j = 1 := by omega
    have hg : ∀ q : FPath G j, Good C j q := by
      rw [he]
      exact good_one C hC
    exact hbad (hg _)
  refine ⟨a, j, ha, hj2, hje, ?_, hbad⟩
  intro c e hce he hej
  by_contra hng
  have hPe : P e := ⟨he, by omega, a + c, by omega, by
    simpa only [segment_segment] using hng⟩
  have := Nat.find_min' hex hPe
  omega

/-- Prepending a fresh neighbor preserves injectivity. -/
def prepend (p : FPath G k) (v : V) (ha : G.Adj v p.val.start)
    (hv : ∀ i, v ≠ p.vertex i) : FPath G (k + 1) :=
  ⟨FWalk.cons v p.val ha, by
    rw [FWalk.cons, Fin.cons_injective_iff]
    exact ⟨by rintro ⟨i, hi⟩; exact hv i hi.symm, p.property⟩⟩

/-- The number of injective paths grows by at least the minimum degree minus
the number of already occupied vertices. -/
theorem card_succ_ge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (t : ℕ) (hd : ∀ v, t + (k + 1) ≤ G.degree v) :
    Fintype.card (FPath G k) * t ≤ Fintype.card (FPath G (k + 1)) := by
  classical
  let A (p : FPath G k) := G.neighborFinset p.val.start \ p.vertices
  have hA (p : FPath G k) : t ≤ (A p).card := by
    have hh := card_le_card (inter_subset_right (s₁ := G.neighborFinset p.val.start)
      (s₂ := p.vertices))
    have he := card_sdiff_add_card_inter (G.neighborFinset p.val.start) p.vertices
    rw [p.card_vertices] at hh
    rw [G.card_neighborFinset_eq_degree] at he
    have := hd p.val.start
    dsimp [A]
    omega
  let f : (Σ p : FPath G k, A p) → FPath G (k + 1) := fun z =>
    z.1.prepend z.2.val ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp z.2.property).1).symm
      (fun i hi => (mem_sdiff.mp z.2.property).2 (hi ▸ z.1.vertex_mem i))
  have hf : Injective f := by
    intro z z' he
    have hp : z.1 = z'.1 := by
      apply Subtype.ext
      have h := congrArg (fun q : FPath G (k + 1) => q.val.tail) he
      simpa only [f, prepend, FWalk.tail_cons] using h
    cases z with | mk p v =>
      cases z' with | mk p' v' =>
        dsimp at hp
        subst p'
        have hv : v = v' := Subtype.ext (congrArg (fun q : FPath G (k + 1) => q.val.start) he)
        cases hv
        rfl
  calc
    Fintype.card (FPath G k) * t = ∑ _p : FPath G k, t := by simp
    _ ≤ ∑ p : FPath G k, (A p).card := sum_le_sum fun p _ => hA p
    _ = Fintype.card (Σ p : FPath G k, A p) := by simp
    _ ≤ _ := Fintype.card_le_of_injective f hf

theorem card_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card (FPath G 0) = Fintype.card V := by
  classical
  let e : FPath G 0 ≃ V := {
    toFun := fun p => p.val.start
    invFun := fun v => ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, fun a b _ => Fin.ext (by omega)⟩
    left_inv := by
      intro p
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact congrArg p.vertex (Fin.ext (by omega))
    right_inv := fun _ => rfl }
  exact Fintype.card_congr e

/-- A uniform minimum-degree lower bound for actual injective paths. -/
theorem card_ge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (t k : ℕ) (hd : ∀ v, t + k ≤ G.degree v) :
    Fintype.card V * t ^ k ≤ Fintype.card (FPath G k) := by
  induction k with
  | zero => simp [card_zero]
  | succ k ih =>
    calc
      _ = (Fintype.card V * t ^ k) * t := by rw [pow_succ, mul_assoc]
      _ ≤ Fintype.card (FPath G k) * t := Nat.mul_le_mul_right _
        (ih (fun v => (Nat.add_le_add_left (Nat.le_succ k) t).trans (hd v)))
      _ ≤ _ := card_succ_ge t hd

/-- Convenient division-free half-degree version. -/
theorem card_ge_half_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d k : ℕ) (hk : 2 * k ≤ d) (hd : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d ^ k ≤ 2 ^ k * Fintype.card (FPath G k) := by
  have hmin : ∀ v, (d - k) + k ≤ G.degree v := fun v => by
    rw [Nat.sub_add_cancel (by omega)]
    exact hd v
  calc
    _ ≤ Fintype.card V * (2 * (d - k)) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    _ = 2 ^ k * (Fintype.card V * (d - k) ^ k) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_ge (d - k) k hmin)

/-- Three consecutive segments determine the full path. -/
theorem eq_of_three_segments (p q : FPath G k) (a b : ℕ) (h : a + b ≤ k)
    (h₁ : p.segment 0 a (by omega) = q.segment 0 a (by omega))
    (h₂ : p.segment a b h = q.segment a b h)
    (h₃ : p.segment (a+b) (k-(a+b)) (by omega) =
      q.segment (a+b) (k-(a+b)) (by omega)) : p = q := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i.val ≤ a
  · have he := congrArg (fun r : FPath G a => r.vertex ⟨i.val, by omega⟩) h₁
    simpa [segment, FWalk.segment, vertex] using he
  by_cases hib : i.val ≤ a+b
  · have he := congrArg (fun r : FPath G b => r.vertex ⟨i.val-a, by omega⟩) h₂
    simpa [segment, FWalk.segment, vertex, Nat.add_sub_of_le (by omega : a ≤ i.val)] using he
  · have he := congrArg (fun r : FPath G (k-(a+b)) => r.vertex ⟨i.val-(a+b), by omega⟩) h₃
    simpa [segment, FWalk.segment, vertex, Nat.add_sub_of_le (by omega : a+b ≤ i.val)] using he

/-- A prescribed segment has at most `Delta^(k-b)` extensions. Prefixes are
reversed so that both unconstrained tails have a prescribed start. -/
theorem card_segment_fiber_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (a b : ℕ) (h : a+b ≤ k) (q : FPath G b) :
    Fintype.card {p : FPath G k // p.segment a b h = q} ≤ Δ ^ (k-b) := by
  classical
  let f : {p : FPath G k // p.segment a b h = q} →
      From G a q.val.start × From G (k-(a+b)) q.val.finish := fun p =>
    (⟨(p.val.segment 0 a (by omega)).reverse, by
      rw [reverse_start]
      have he := congrArg (fun r : FPath G b => r.val.start) p.property
      simpa [segment, FWalk.start_segment, FWalk.finish_segment] using he⟩,
     ⟨p.val.segment (a+b) (k-(a+b)) (by omega), by
      have he := congrArg (fun r : FPath G b => r.val.finish) p.property
      simpa [segment, FWalk.start_segment, FWalk.finish_segment] using he⟩)
  have hf : Injective f := by
    intro p p' he
    apply Subtype.ext
    apply eq_of_three_segments p.val p'.val a b h
    · have hh := congrArg (fun z : From G a q.val.start × From G (k-(a+b)) q.val.finish =>
        z.1.val.reverse) he
      simpa only [f, reverse_reverse] using hh
    · exact p.property.trans p'.property.symm
    · exact congrArg (fun z : From G a q.val.start × From G (k-(a+b)) q.val.finish => z.2.val) he
  calc
    _ ≤ Fintype.card (From G a q.val.start × From G (k-(a+b)) q.val.finish) :=
      Fintype.card_le_of_injective f hf
    _ ≤ Δ ^ a * Δ ^ (k-(a+b)) := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (card_from_le Δ hΔ _ _) (card_from_le Δ hΔ _ _)
    _ = Δ ^ (k-b) := by rw [← pow_add]; congr 1; omega

/-- Extension estimate for any genuine finite segment family. -/
theorem card_segment_mem_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (a b : ℕ) (h : a+b ≤ k)
    (s : Finset (FPath G b)) :
    ((univ : Finset (FPath G k)).filter (fun p => p.segment a b h ∈ s)).card ≤
      s.card * Δ ^ (k-b) := by
  classical
  let f : {p : FPath G k // p.segment a b h ∈ s} →
      Σ q : s, {p : FPath G k // p.segment a b h = q.val} :=
    fun p => ⟨⟨p.val.segment a b h, p.property⟩, ⟨p.val, rfl⟩⟩
  have hf : Injective f := by
    intro p q he
    exact Subtype.ext (congrArg (fun z : Σ q : s,
      {p : FPath G k // p.segment a b h = q.val} => z.2.val) he)
  calc
    _ = Fintype.card {p : FPath G k // p.segment a b h ∈ s} := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card (Σ q : s, {p : FPath G k // p.segment a b h = q.val}) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ q : s, Fintype.card {p : FPath G k // p.segment a b h = q.val} := Fintype.card_sigma
    _ ≤ ∑ _q : s, Δ ^ (k-b) := sum_le_sum fun q _ => card_segment_fiber_le Δ hΔ a b h q.val
    _ = _ := by simp

/-- Union bound over all positions of a shortest heavy segment. -/
theorem card_not_clean_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (hC : 1 ≤ C 1) (ell : ℕ)
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    ((univ : Finset (FPath G k)).filter (fun p => ¬ Clean C ell p)).card ≤
      ∑ j ∈ Icc 2 ell, (k+1) * (heavyCount G C j * Δ ^ (k-j)) := by
  classical
  let E (j a : ℕ) : Finset (FPath G k) :=
    if h : a+j ≤ k then univ.filter (fun p => Heavy C j (p.segment a j h)) else ∅
  have hE (j a : ℕ) : (E j a).card ≤ heavyCount G C j * Δ ^ (k-j) := by
    dsimp [E]
    split_ifs with h
    · simpa only [heavyCount, mem_filter, mem_univ, true_and] using
        card_segment_mem_le (k := k) Δ hΔ a j h
          ((univ : Finset (FPath G j)).filter (Heavy C j))
    · simp
  calc
    _ ≤ ((Icc 2 ell).biUnion (fun j => (range (k+1)).biUnion (E j))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨a, j, h, hj, hje, hpj⟩ := exists_heavy_segment C hC ell p (mem_filter.mp hp).2
      refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj, hje⟩, mem_biUnion.mpr
        ⟨a, mem_range.mpr (by omega), ?_⟩⟩
      simp only [E, dif_pos h, mem_filter, mem_univ, true_and]
      exact hpj
    _ ≤ ∑ j ∈ Icc 2 ell, ((range (k+1)).biUnion (E j)).card := card_biUnion_le
    _ ≤ ∑ j ∈ Icc 2 ell, ∑ a ∈ range (k+1), (E j a).card :=
      sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ j ∈ Icc 2 ell, ∑ _a ∈ range (k+1), heavyCount G C j * Δ ^ (k-j) :=
      sum_le_sum fun j _ => sum_le_sum fun a _ => hE j a
    _ = _ := by simp

/-- Integral negligibility survives extension to longer paths, with a fixed
loss independent of the host order and degree. -/
theorem mul_card_not_clean_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (hC : 1 ≤ C 1) (ell : ℕ) (hell : ell ≤ k)
    (K d T : ℕ) (hK : 1 ≤ K) (hΔ : ∀ v, G.degree v ≤ K*d)
    (hheavy : ∀ j, 2 ≤ j → j ≤ ell → T * heavyCount G C j ≤ Fintype.card V * d^j) :
    T * ((univ : Finset (FPath G k)).filter (fun p => ¬ Clean C ell p)).card ≤
      ((ell+1)*(k+1)*K^k) * (Fintype.card V * d^k) := by
  classical
  have hterm (j : ℕ) (hj : j ∈ Icc 2 ell) :
      T * (heavyCount G C j * (K*d)^(k-j)) ≤ K^k * (Fintype.card V * d^k) := by
    have hje : j ≤ ell := (mem_Icc.mp hj).2
    have hjk : j ≤ k := hje.trans hell
    calc
      _ = (T * heavyCount G C j) * (K*d)^(k-j) := by ring
      _ ≤ (Fintype.card V * d^j) * (K*d)^(k-j) :=
        Nat.mul_le_mul_right _ (hheavy j (mem_Icc.mp hj).1 hje)
      _ ≤ (Fintype.card V * d^j) * (K^k * d^(k-j)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right hK (Nat.sub_le k j)))
      _ = K^k * (Fintype.card V * (d^j*d^(k-j))) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjk]
  calc
    _ ≤ T * (∑ j ∈ Icc 2 ell, (k+1) * (heavyCount G C j * (K*d)^(k-j))) :=
      Nat.mul_le_mul_left _ (card_not_clean_le C hC ell (K*d) hΔ)
    _ = ∑ j ∈ Icc 2 ell, (k+1) * (T * (heavyCount G C j * (K*d)^(k-j))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ _j ∈ Icc 2 ell, (k+1) * (K^k * (Fintype.card V * d^k)) :=
      sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hterm j hj)
    _ ≤ (ell+1) * ((k+1) * (K^k * (Fintype.card V * d^k))) := by
      simp only [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simp; omega)
    _ = _ := by ring

/-- Quantitative clean-family lower bound. All constants are integers. -/
theorem many_clean [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (hC : 1 ≤ C 1) (ell : ℕ) (hell : ell ≤ k)
    (K d : ℕ) (hK : 1 ≤ K) (hdk : 2*k ≤ d)
    (hd : ∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d)
    (hheavy : ∀ j, 2 ≤ j → j ≤ ell →
      (2^(k+1)*((ell+1)*(k+1)*K^k)) * heavyCount G C j ≤ Fintype.card V * d^j) :
    Fintype.card V * d^k ≤
      2^(k+1) * ((univ : Finset (FPath G k)).filter (Clean C ell)).card := by
  classical
  let B := ((univ : Finset (FPath G k)).filter (fun p => ¬ Clean C ell p)).card
  let A := ((univ : Finset (FPath G k)).filter (Clean C ell)).card
  let R := (ell+1)*(k+1)*K^k
  have hR : 0 < R := by dsimp [R]; positivity
  have hb := mul_card_not_clean_le C hC ell hell K d (2^(k+1)*R) hK
    (fun v => (hd v).2) hheavy
  change (2^(k+1)*R)*B ≤ R*(Fintype.card V*d^k) at hb
  have hb' : 2^(k+1)*B ≤ Fintype.card V*d^k := by
    exact Nat.le_of_mul_le_mul_left (by
      simpa only [mul_left_comm, mul_assoc] using hb) hR
  have hc : A+B = Fintype.card (FPath G k) := by
    exact (card_filter_add_card_filter_not (s := univ) (p := Clean C ell)).trans card_univ
  have ha := card_ge_half_degree d k hdk (fun v => (hd v).1)
  change Fintype.card V*d^k ≤ 2^(k+1)*A
  rw [pow_succ] at hb' ⊢
  rw [← hc] at ha
  nlinarith

end FPath

/-- The shared path-negligibility property supplies a positive-density family
of clean length-`ell+2` paths in every sufficiently large-degree host. -/
theorem PathNegligible.many_clean {W : Type*} {F : SimpleGraph W} {ell : ℕ}
    (hneg : PathNegligible F ell) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (C : ℕ → ℕ) (d₀ : ℕ), 1 ≤ C 1 ∧ 2*(ell+2) ≤ d₀ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → F.Free G →
        n*d^(ell+2) ≤ 2^(ell+3) *
          ((univ : Finset (FPath G (ell+2))).filter (FPath.Clean C ell)).card := by
  classical
  let T := 2^(ell+3)*((ell+1)*(ell+3)*K^(ell+2))
  have hT : 1 ≤ T := by dsimp [T]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨C, d₀, hC, hbound⟩ := hneg K T hK hT
  refine ⟨C, max d₀ (2*(ell+2)), hC, le_max_right _ _, ?_⟩
  intro n G _ d hdd hd hfree
  have hh := FPath.many_clean (G := G) (k := ell+2) C hC ell (by omega)
    K d hK ((le_max_right _ _).trans hdd) hd
    (fun j hj hje => by simpa [T] using hbound n G d ((le_max_left _ _).trans hdd) hd hfree j hj hje)
  simpa using hh

end Erdos571.Upper
