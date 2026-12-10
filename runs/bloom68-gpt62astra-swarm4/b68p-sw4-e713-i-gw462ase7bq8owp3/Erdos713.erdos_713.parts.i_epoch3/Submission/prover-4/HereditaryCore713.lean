import Submission.HereditaryCount713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # A density maximizer and its cropped two-step neighborhoods
The maximizer is taken *after* removing weak spines. Its edges still route
in the ambient host. The codegree calculation needs no maximum-degree bound.
-/
namespace Erdos713.Hereditary
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def vol (s : Finset V) : ℝ := s.card * Real.sqrt s.card

theorem erase_mass (G : SimpleGraph V) {s : Finset V} {h : V} (hh : h ∈ s) :
    mass G (s.erase h) (s.erase h) + 2*(nb G s h).card = mass G s s := by
  have eq1 (t : Finset V) : mass G (s.erase h) t + (nb G t h).card = mass G s t :=
    sum_erase_add s _ hh
  have nbdel : nb G (s.erase h) h = nb G s h := by
    ext x; simp only [mem_nb,mem_erase]; exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne',h.1⟩,h.2⟩⟩
  have a := eq1 (s.erase h); have b := eq1 s
  rw [nbdel, mass_comm G s (s.erase h)] at a; omega

/-- Passing to a maximizer inside `host` gives both a local edge budget and
minimum degree. There is no assertion that a degree-core is itself induced. -/
theorem exists_dense_core (G : SimpleGraph V) (host : Finset V) (b : ℝ) (hb : 0 < b)
    (hover : b * vol host < mass G host host) :
    ∃ (s : Finset V) (L : ℝ), s ⊆ host ∧ s.Nonempty ∧ b < L ∧
      (∀ t ⊆ s, (mass G t t : ℝ) ≤ L * vol t) ∧
      ∀ h ∈ s, L * Real.sqrt s.card ≤ 2*(nb G s h).card := by
  let dens := fun t : Finset V => (mass G t t : ℝ) / vol t
  have hp : host.Nonempty := by
    by_contra! he; simp [he,mass,vol] at hover
  have vpos {t : Finset V} (ht : t.Nonempty) : 0 < vol t := by
    have hc : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.mpr ht
    dsimp [vol]; positivity
  obtain ⟨s,hs,hmax⟩ := exists_max_image host.powerset dens (powerset_nonempty _)
  have hL : b < dens s := ((lt_div_iff₀ (vpos hp)).2 hover).trans_le (hmax _ (mem_powerset.2 (Subset.rfl)))
  have hsne : s.Nonempty := by
    by_contra! he; simp [he,dens,vol] at hL; linarith
  have budget {t : Finset V} (ht : t ⊆ s) : (mass G t t : ℝ) ≤ dens s * vol t := by
    rcases t.eq_empty_or_nonempty with rfl|hne
    · simp [mass,vol]
    · exact (div_le_iff₀ (vpos hne)).1 (hmax t (mem_powerset.2 (ht.trans (mem_powerset.1 hs))))
  refine ⟨s,dens s,mem_powerset.1 hs,hsne,hL,fun t ht => budget ht,?_⟩
  intro h hh
  have hden : dens s * vol s = mass G s s := div_mul_cancel₀ _ (vpos hsne).ne'
  have hm : (mass G (s.erase h) (s.erase h) : ℝ) + 2*(nb G s h).card = mass G s s := by
    exact_mod_cast erase_mass G hh
  have hcard : ((s.erase h).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hh
  have hvol : vol (s.erase h) + Real.sqrt s.card ≤ vol s := by
    have hle : Real.sqrt (s.erase h).card ≤ Real.sqrt s.card := Real.sqrt_le_sqrt (by linarith)
    dsimp [vol]; calc
      _ ≤ ((s.erase h).card : ℝ) * Real.sqrt s.card + Real.sqrt s.card := by gcongr
      _ = _ := by rw [← hcard]; ring
  linarith [mul_le_mul_of_nonneg_left hvol (hb.trans hL).le, budget (erase_subset h s)]

/-- Candidate line vertices: each has many ways of choosing the port in `R`. -/
def targets (G : SimpleGraph V) (s R : Finset V) (k : ℕ) := s.filter fun z => k < (nb G R z).card

/-- With minimum degree `4*r`, crop the rich partners to exactly `r`. The
outgoing rectangle gets at least `r²` edges with multiplicity, even if its
sides overlap. The line side is no smaller than the cropped side. -/
theorem crop_row (G : SimpleGraph V) (s : Finset V) {k r : ℕ} (hr : 0 < r)
    (hk : k*s.card ≤ r^2) (hd : ∀ h ∈ s, 4*r ≤ (nb G s h).card) {h : V} (hh : h ∈ s) :
    ∃ R ⊆ rich G s k h, R.card = r ∧ r^2 ≤ mass G R (targets G s R k) ∧ r ≤ (targets G s R k).card := by
  let X := nb G s h
  let B := rich G s k h
  have inc (U : Finset V) (hu : U ⊆ s) : U.card*(4*r) ≤ mass G U s := calc
    _ = ∑ _u ∈ U, 4*r := by simp
    _ ≤ _ := sum_le_sum fun u hu' => hd u (hu hu')
  have av := inc X (filter_subset _ _)
  have split := sum_split_le s B (fun u => (cmn G s h u).card) (filter_subset _ _) (k := k)
    (fun u hu hn => le_of_not_gt fun hc => hn (mem_rich.mpr ⟨hu,hc⟩))
  rw [sum_cmn,sum_cmn] at split
  have cardB : r ≤ B.card := by
    by_contra! hl
    have xd : 4*r ≤ X.card := hd h hh
    have bnd := mass_le_mul G X B
    have lt := Nat.mul_lt_mul_of_pos_left hl (show 0 < X.card by omega)
    change mass G X s ≤ mass G X B + k*s.card at split
    nlinarith [Nat.mul_le_mul_right r xd]
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq cardB
  have sub : R ⊆ s := hR.trans (filter_subset _ _)
  let T := targets G s R k
  have lower := inc R sub
  have hsplit := sum_split_le s T (fun u => (nb G R u).card) (filter_subset _ _) (k := k)
    (fun u hu hn => le_of_not_gt fun hc' => hn (mem_filter.mpr ⟨hu,hc'⟩))
  change mass G s R ≤ mass G T R + k*s.card at hsplit
  rw [mass_comm G s R,mass_comm G T R] at hsplit
  rw [hc] at lower
  have good : r^2 ≤ mass G R T := by nlinarith
  refine ⟨R,hR,hc,good,?_⟩
  have mx := mass_le_mul G R T; rw [hc] at mx
  exact Nat.le_of_mul_le_mul_left (by simpa [sq] using good.trans mx) hr

end
end Erdos713.Hereditary
