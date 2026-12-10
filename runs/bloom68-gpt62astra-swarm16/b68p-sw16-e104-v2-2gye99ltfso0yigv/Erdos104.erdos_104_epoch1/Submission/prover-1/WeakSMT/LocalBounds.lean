import Submission.WeakSMT.HeightAtlas

namespace Erdos104.Disc
open LaurentSeries Filter MvPolynomial
open Fuchs (val₂)
variable {K F V : Type*} [Field K] [Field F]
local notation "R" => PowerSeries F
local notation "L" => LaurentSeries F
local notation "emb" => HahnSeries.ofPowerSeries ℤ F
local notation "Δ" => LaurentSeries.derivative F
local notation "π" => (PowerSeries.X : R)

lemma map_shift {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : Biv A) (y v l : A) :
    map f (shift y v l p) = shift (f y) (f v) (f l) (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
    rcases hi with rfl|rfl <;> simp [hp,shift] at hp ⊢

namespace Atlas
variable (G : Atlas K F V)

lemma eventually_integral (a : K) : ∀ᶠ v in cofinite, ∃ r : R, emb r = (G.c v).e a := by
  filter_upwards [G.loc a] with v hv
  exact ⟨_, (positive_part (le_of_eq hv.symm)).symm⟩

lemma eventually_poly (p : Biv K) : ∀ᶠ v in cofinite, ∃ q : Biv R, map emb q = map (G.c v).e p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [G.eventually_integral c] with v hv
    obtain ⟨r,hr⟩ := hv
    exact ⟨C r,by simp [hr]⟩
  | add p q hp hq =>
    filter_upwards [hp,hq] with v hv hw
    obtain ⟨u,hu⟩ := hv
    obtain ⟨b,hb⟩ := hw
    exact ⟨u+b,by simp [hu,hb]⟩
  | mul_X p i hp =>
    filter_upwards [hp] with v hv
    obtain ⟨q,hq⟩ := hv
    exact ⟨q*X i,by simp [hq]⟩

lemma eventually_trans (p : Biv K) (a : K) :
    ∀ᶠ v in cofinite, ∃ q : Biv R, map emb q = (G.c v).trans p a := by
  filter_upwards [G.eventually_poly p, G.eventually_integral a, G.eventually_integral (G.D a),G.ram] with v hp ha hd hl
  obtain ⟨q,hq⟩ := hp
  obtain ⟨α,hα⟩ := ha
  obtain ⟨β,hβ⟩ := hd
  obtain ⟨l,hl⟩ : ∃ r : R, emb r=(G.c v).lam := ⟨_,(positive_part (le_of_eq hl.symm)).symm⟩
  exact ⟨shift α β l q, by rw [map_shift,hα,hβ,hl,hq,Chart.trans]⟩

/-- Outside finitely many places the cost of translating the equation to
the target's jet vanishes. At the other places it is bounded independently
of the candidate. -/
lemma ordinary_pay (p : Biv K) (a : K) (ha : val₂ p a (G.D a)=0) :
    ∃ b : V → ℕ, (Function.support b).Finite ∧
      ∀ s : K, val₂ p s (G.D s)≠0 → ∀ v : V,
        (G.c v).excess s a ≤ ((G.c v).e (val₂ p s (G.D s))).order.toNat + b v := by
  classical
  let ok := fun v : V => ∃ q : Biv R, map emb q = (G.c v).trans p a
  have hB : {v | ¬ok v}.Finite := Filter.eventually_cofinite.mp (G.eventually_trans p a)
  let b := fun v => if ok v then 0 else Classical.choose (clear_local ((G.c v).trans p a))
  refine ⟨b,hB.subset (fun v hv ho => hv (by simp [b,ho])),fun s hs v => ?_⟩
  by_cases hv : ok v
  · obtain ⟨q,hq⟩ := hv
    have hq' : map emb q = C (emb (π^0))* (G.c v).trans p a := by simpa using hq
    exact ((by simpa using (G.c v).pay p a s hq' ha hs) : (G.c v).excess s a ≤ _).trans (Nat.le_add_right _ _)
  · obtain ⟨q,hq⟩ := Classical.choose_spec (clear_local ((G.c v).trans p a))
    simpa only [b,if_neg hv, Nat.add_comm] using (G.c v).pay p a s hq ha hs

/-- An entire solution family through a fixed separant-nonzero solution
has only bounded *total* excess tangency with it. -/
lemma leaf_pay [CharZero F] (p : Biv K) (a : K) (ha : val₂ p a (G.D a)=0)
    (hsep : val₂ (pderiv 1 p) a (G.D a) ≠ 0) :
    ∃ b : V → ℕ, (Function.support b).Finite ∧
      ∀ s : K, val₂ p s (G.D s)=0 → ∀ v : V, (G.c v).excess s a ≤ b v := by
  classical
  let ok := fun v : V => ∀ s, val₂ p s (G.D s)=0 → (G.c v).excess s a=0
  have hB : {v | ¬ok v}.Finite := by
    apply Filter.eventually_cofinite.mp
    filter_upwards [G.eventually_trans p a, G.loc (val₂ (pderiv 1 p) a (G.D a)),G.ram] with v hv ho hl
    obtain ⟨q,hq⟩ := hv
    exact (G.c v).simple p a hq ha hsep ho hl
  let b := fun v => if ok v then 0 else Classical.choose ((G.c v).cap p a ha hsep)
  refine ⟨b,hB.subset (fun v hv ho => hv (by simp [b,ho])),fun s hs v => ?_⟩
  by_cases h : ok v
  · simp [b,h,h s hs]
  · simpa only [b,if_neg h] using Classical.choose_spec ((G.c v).cap p a ha hsep) s hs

end Atlas
end Erdos104.Disc
