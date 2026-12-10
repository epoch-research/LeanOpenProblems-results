import Submission.PacketCore31
import Submission.PacketScales7
import Submission.HeavyKST5

/-! # From a clipped forbidden-free host to many routable endpoints

Finite left and right classes can be any two types equipped with injections
into the common host. The scale thresholds in the resulting estimate do not
depend on these types or the host relation. -/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical BigOperators

namespace Erdos713.EndpointFromCore
open PacketCore
variable {X Y V U : Type*} [Fintype X] [Fintype Y] [Fintype V]
variable {R : X → Y → Prop} {G : SimpleGraph V} {ix : X ↪ V} {iy : Y ↪ V}
variable (hR : ∀ x y, R x y → G.Adj (ix x) (iy y))
include hR

private theorem map_N (x : X) : (N R x).map iy ⊆ G.neighborFinset (ix x) := by
  classical
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
  simpa using hR _ _ (mem_N.mp hy)

private theorem map_P (l : Y) : (P R l).map ix ⊆ G.neighborFinset (iy l) := by
  classical
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  simpa using (hR _ _ (mem_P.mp hx)).symm

private theorem card_N_le (x : X) : (N R x).card ≤ G.degree (ix x) := by
  classical
  simpa using card_le_card (map_N hR x)

private theorem card_P_le (l : Y) : (P R l).card ≤ G.degree (iy l) := by
  classical
  simpa using card_le_card (map_P hR l)

private theorem codegX_le (x p : X) : (cnX R x p).card ≤ HeavyKST.codeg G (ix x) (ix p) := by
  classical
  rw [← card_map iy, HeavyKST.codeg_eq_inter_card]
  refine card_le_card ?_
  intro v hv
  obtain ⟨u, h, rfl⟩ := mem_map.mp hv
  obtain ⟨hx,hp⟩ := (mem_cnX R).mp h
  simp [hR _ _ hx, hR _ _ hp]

private theorem codegY_le (u l : Y) : (cnY R u l).card ≤ HeavyKST.codeg G (iy u) (iy l) := by
  classical
  rw [← card_map ix, HeavyKST.codeg_eq_inter_card]
  refine card_le_card ?_
  intro v hv
  obtain ⟨p, h, rfl⟩ := mem_map.mp hv
  obtain ⟨hu,hl⟩ := (mem_cnY R).mp h
  simp [(hR _ _ hu).symm, (hR _ _ hl).symm]

private theorem badX_le (z : ℕ) (x : X) :
    (badX R z x).card ≤ (HeavyKST.partners G z (ix x)).card + 1 := by
  classical
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [← card_map ix]; apply card_le_card; intro v hv
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hv
  exact (HeavyKST.mem_partners ..).mpr ((mem_filter.mp hp).2.le.trans (codegX_le hR x p))

private theorem badY_le (z : ℕ) (u : Y) :
    (badY R z u).card ≤ (HeavyKST.partners G z (iy u)).card + 1 := by
  classical
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [← card_map iy]; apply card_le_card; intro v hv
  obtain ⟨l, hl, rfl⟩ := mem_map.mp hv
  exact (HeavyKST.mem_partners ..).mpr ((mem_filter.mp hl).2.le.trans (codegY_le hR u l))

/-- Ambient-host upper bound for a restricted bipartite walk cell. -/
theorem links_le_walk3 (x : X) (l : Y) : links R (P R l) (N R x) ≤ PacketGrowth.walk3 G (ix x) (iy l) := by
  classical
  unfold PacketGrowth.walk3 links
  calc
    _ ≤ ∑ p ∈ P R l, (G.neighborFinset (ix p) ∩ G.neighborFinset (ix x)).card := by
      refine sum_le_sum fun p _ ↦ ?_
      rw [← HeavyKST.codeg_eq_inter_card]
      simpa only [HeavyKST.codeg_comm G (ix x), cnX] using codegX_le hR x p
    _ = ∑ v ∈ (P R l).map ix, (G.neighborFinset v ∩ G.neighborFinset (ix x)).card := by simp
    _ ≤ _ := sum_le_sum_of_subset (map_P hR l)

/-- Finite wrapper requiring degree hypotheses only on the ambient graph and
minimum degrees in the oriented/winnowed relation. `s` is the order of H. -/
theorem degree_bound {W : Type*} [Fintype W] {H : SimpleGraph W} (hB : H.IsBipartite) (hf : H.Free G)
    {D d z s Q k : ℕ} (hD : ∀ v, G.degree v ≤ D) (hs : s = Fintype.card W) (hz : s ≤ z)
    (hDQ : D ≤ Q * (z + 1 - s)) (hmin : ∀ p, d ≤ (N R p).card) (hmin' : ∀ u, d ≤ (P R u).card)
    (x : X) {M : ℕ} (hM : ∀ l, PacketGrowth.walk3 G (ix x) (iy l) ≤ M) :
    d ^ 3 ≤ (endpoints R k x).card * M + Fintype.card Y * (3 * k * z + D) +
      2 * (Q ^ s * (s-1) + 1) * D ^ 2 := by
  classical
  subst s
  have hK (v : V) := HeavyKST.card_partners_le G (HeavyKST.free_biclique_of_free hB hf) v hz ((hD v).trans hDQ)
  exact endpoint_degree_bound R hmin hmin' (fun p ↦ (card_N_le hR p).trans (hD _))
    (fun u ↦ (card_P_le hR u).trans (hD _)) x ((badX_le hR _ _).trans (by gcongr; exact hK _))
    (fun u ↦ (badY_le hR _ _).trans (by gcongr; exact hK _)) (fun l ↦ (links_le_walk3 hR x l).trans (hM l))


omit hR [Fintype X] [Fintype Y] [Fintype V] in
/-- The pointwise degree conclusion, uniform over orientable rich subrelations of
all sufficiently large `H`-free host graphs of the indicated degree scale. The
error-budget order is: choose the blocker budget `k` first, THEN the common-neighbor
cutoff (inside `PacketGrowth.eventual_packet_growth_nat`). No hypothesis comparing
`k` to the constant on the boundary exponent is needed. -/
theorem eventually_many_endpoints {W : Type*} [Fintype W] {H : SimpleGraph W} (hB : H.IsBipartite)
    {p c A C : ℝ} (hp₁ : 1 / 2 ≤ p) (hp₂ : p < 1) (hc : c ≠ 0) (hA : 0 < A) (hC : 0 < C)
    (hcritical : p = 1/2 → 8 * C ≤ A ^ 3) (k : ℕ)
    (hLaw : IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ)) (fun n : ℕ ↦ c * (n : ℝ) ^ (p + 1))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), H.Free G →
      ∀ d D : ℕ, A * (n : ℝ) ^ p ≤ (d : ℝ) → d ≤ D → (D : ℝ) ≤ C * (n : ℝ) ^ p →
      (∀ v, G.degree v ≤ D) → ∀ (X : Type*) (Y : Type*) [Fintype X] [Fintype Y]
        (ix : X ↪ Fin n) (iy : Y ↪ Fin n) (R : X → Y → Prop),
        (∀ x y, R x y → G.Adj (ix x) (iy y)) → (∀ x, d ≤ (N R x).card) → (∀ y, d ≤ (P R y).card) →
        ∀ x, κ * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((endpoints R k x).card : ℝ) := by
  classical
  obtain ⟨B, hBpos, hwalk⟩ := PacketGrowth.exists_walk3_cap (by linarith : 0 ≤ p + 1) hc hLaw
  obtain ⟨κ, hκ, hg⟩ := PacketGrowth.eventual_packet_growth_nat hp₁ hp₂ hA hC hBpos hcritical k (Fintype.card W)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hg] with n hn
  intro G hf d D h1 h2 h3 hD X Y _ _ ix iy R hR hmin hmin' x
  obtain ⟨⟨hz,hDQ,-⟩, hbound⟩ := hn d D h1 h2 h3
  let _ : DecidableEq (Fin n) := fun a b ↦ Classical.propDecidable (a = b)
  let M := ⌊B * (D : ℝ) ^ (p + 1)⌋₊
  have hM (l : Y) : PacketGrowth.walk3 G (ix x) (iy l) ≤ M :=
    Nat.le_floor (hwalk G hf (ix x) (iy l) D (hD _) (hD _))
  have hcount := degree_bound hR (k := k) hB hf hD rfl hz hDQ hmin hmin' x hM
  apply hbound _ _ _ _ _ (le_refl _) _ hcount
  · exact Nat.floor_le (by positivity)
  · simpa using Fintype.card_le_of_embedding iy

end Erdos713.EndpointFromCore
