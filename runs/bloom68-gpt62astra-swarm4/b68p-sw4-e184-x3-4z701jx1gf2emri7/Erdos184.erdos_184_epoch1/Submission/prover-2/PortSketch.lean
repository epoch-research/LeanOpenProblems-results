import Submission.PortSketchAPI
import Submission.LiftPass
import Submission.RouteFrames
import Submission.Enrich
import Submission.SolveBlueprint

/-! Sparse compression by retaining the heavy core vertices, lifting the stub
quotient, and adjoining the frames for the remaining active links. -/

namespace E184

/-- The mixed pass handles non-stub links, and lifting the stub quotient handles
only the remaining links. The untouched outside graph incurs no hole mass. -/
theorem portSketch_of_mixed (mix : MixedPass) : PortSketch := by
  classical
  intro v cs active rest τ L S k hg hr hd cores hinner hL
  let T := S.filter (fun z => τ < (nbrs v active z).card)
  let D := (v \ S) ∪ T
  have hS : S ⊆ v := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Enrich.mem_carriers.mp hx
    exact (cores c hc).1 hxc
  have hT : T ⊆ S := Finset.filter_subset ..
  have heavy : T.card * τ ≤ 2 * active.card := by
    have sub : T ⊆ v.filter (fun z => τ ≤ (nbrs v active z).card) := by
      intro z hz
      obtain ⟨hzS, hdeg⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hS hzS, le_of_lt hdeg⟩
    calc
      _ ≤ _ := Nat.mul_le_mul_right τ (Finset.card_le_card sub)
      _ ≤ active.card * 2 := saturated_card_mul_le v active τ
      _ = _ := Nat.mul_comm ..
  have light : ∀ z ∈ S \ T, (nbrs v active z).card ≤ τ := by
    intro z hz
    obtain ⟨hzS, hn⟩ := Finset.mem_sdiff.mp hz
    exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hzS, h⟩)

  obtain ⟨E, rest_sub, sub, noLL, single, ⟨Q⟩⟩ :=
    mix v T cs active rest τ L hg hr hd cores hT light hinner hL
  have graph : IsGraph v E := by
    intro x y hxy
    rcases Finset.mem_union.mp (sub hxy) with h | h
    · obtain ⟨hx, hy, hne⟩ := hr h
      exact ⟨Finset.sdiff_subset hx, Finset.sdiff_subset hy, hne⟩
    · exact hg h
  have deg : ∀ z ∈ S \ T, (nbrs v E z).card ≤ τ := by
    intro z hz
    refine (Finset.card_le_card ?_).trans (light z hz)
    intro y hy
    obtain ⟨hyv, hzy⟩ := mem_nbrs.mp hy
    refine mem_nbrs.mpr ⟨hyv, (Finset.mem_union.mp (sub hzy)).resolve_left ?_⟩
    intro hrest
    exact (Finset.mem_sdiff.mp (hr hrest).1).2 (Finset.mem_sdiff.mp hz).1
  obtain ⟨w, f, hf, hw, he, lift⟩ := liftPass v T cs E τ graph hd cores hT noLL single deg

  have rest_cut : rest ⊆ cut E D D := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact mem_cut.mpr ⟨rest_sub he, x, Finset.mem_union_left _ (hr he).1,
        y, Finset.mem_union_left _ (hr he).2.1, rfl⟩
  have nonactual : E \ cut E D D ⊆ active := by
    intro e he
    obtain ⟨he, hcut⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (sub he)).resolve_left fun h => hcut (rest_cut h)

  refine ⟨T.card, w, f, heavy, hf, hw.trans (Nat.add_le_add_right (Finset.card_union_le ..) _),
    he.trans ((Finset.card_le_card sub).trans (Finset.card_union_le ..)), ?_⟩
  intro p hp
  obtain ⟨P⟩ := lift p hp
  have A := P.append Q Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset sub] at A
  refine ⟨A.mono (fun _ h => h) le_rfl ?_ ?_ ?_ ?_⟩
  · have bound := Finset.card_le_card nonactual
    change 2 * (E \ cut E D D).card + active.card ≤ 3 * active.card
    omega
  · change τ + (k*k+k)*τ ≤ (k*k+k+1)*τ
    rw [Nat.add_mul (k*k+k) 1, Nat.one_mul, Nat.add_comm τ]
  · exact max_le (by omega) (by omega)
  · change max k (2*L) ≤ 2*L+k
    exact max_le (by omega) (by omega)

end E184
