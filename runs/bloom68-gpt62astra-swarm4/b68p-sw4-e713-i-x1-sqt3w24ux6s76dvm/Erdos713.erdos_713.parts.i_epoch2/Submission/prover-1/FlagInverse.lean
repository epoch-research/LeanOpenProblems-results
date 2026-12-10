import Submission.FlagPeel713
import Submission.FlagInverseFresh
import Submission.InvEnd

/-! # Structural inverse for the concrete guarded flag graph

The conventions for the trim and the fresh-root test are identified in
`FlagInverseFresh`. Mass is directed (`2 * #edges`); the critical normalized
mass for `r = cap k` is therefore `√r`, not `√r/2`.

* `of_trimmed_moments`: the inverse for already trimmed hosts with negligible
  normalized heavy-pair and low-square sum. Calls `Inv713.inv_end` directly.
* `of_trimmed`: the same conclusion from polynomial `FlagTrim.Counts` on those hosts.
* `of_counts`: hereditary counts on spanning subgraphs suffice for original hosts;
  `of_counts_edges` accepts the undirected edge-density normalization.
* `Recovered` spells out the literal `Fin`-indexed base, freeness, containment,
  and limit (on the original host order), for arbitrary filters.
-/

noncomputable section
namespace FlagInverse
open SimpleGraph Finset FlagGraph713 Inv713 Filter
open scoped Classical Topology

variable {V : Type*} [Fintype V]

theorem coarse_degree_cap (G : SimpleGraph V) :
    (FlagTrim.coarse G).maxDegree ≤ invD (Fintype.card V) := by
  apply (FlagTrim.coarse_maxDegree G).trans
  rw [invD, FlagTrim.degreeCap, show (1/2 + 5/1000 : ℝ) = 505/1000 by norm_num]
  exact Nat.floor_le_ceil _

theorem coarse_list_cap (G : SimpleGraph V) (x v : V) (ha : (FlagTrim.coarse G).Adj x v) :
    h (FlagTrim.coarse G) (invL (Fintype.card V)) x v ≤ invK (Fintype.card V) :=
  (FlagTrim.coarse_lists G x v ha).trans (Nat.floor_le_ceil _)

/-- With valid fresh thresholds, the full (not a chosen subfamily) collection
of rich `r`-sets is pairwise disjoint. -/
theorem cliques_disjoint (G : SimpleGraph V) {k L K D s b : ℕ} (th : FreshThresholds k L K D s b)
    (deg : G.maxDegree ≤ D) (lists : ∀ x v, G.Adj x v → h G L x v ≤ K) (free : (H k).Free G) :
    let U := good G L (cap k) s
    (invCliques G U b (cap k) : Set (Finset V)).PairwiseDisjoint id := by
  have hh := (clique_obstructions G th deg lists free).2
  dsimp only
  intro X hx Y hy ne
  obtain ⟨sx,rx⟩ := mem_invCliques.mp hx
  obtain ⟨sy,ry⟩ := mem_invCliques.mp hy
  exact hh X Y sx sy rx ry ne

theorem eventually_fresh (k : ℕ) : ∀ᶠ n in atTop,
    FreshThresholds k (invL n) (invK n) (invD n) (invS n) (invB n) :=
  (inv_thresholds (freshConstant k)).mono fun _ ⟨hl,hk,hs,hb⟩ => ⟨hl,hk,hs,hb⟩

section Sequences
variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, Fintype (W i)]

/-- A single eventual set of indices satisfies *both* combinatorial obstructions
at the fixed parameters. The list bound is only at adjacent pairs. -/
theorem eventually_obstructions (k : ℕ) (R : (i : ι) → SimpleGraph (W i))
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop) (free : ∀ i, (H k).Free (R i))
    (deg : ∀ᶠ i in l, (R i).maxDegree ≤ invD (Fintype.card (W i)))
    (lists : ∀ᶠ i in l, ∀ x v, (R i).Adj x v → h (R i) (invL (Fintype.card (W i))) x v ≤ invK (Fintype.card (W i))) :
    ∀ᶠ i in l, let n := Fintype.card (W i)
               let U := good (R i) (invL n) (cap k) (invS n)
               (∀ S : Finset (W i), S.card = cap k + 1 → ¬rich (R i) U (invB n) 5 S) ∧
               (invCliques (R i) U (invB n) (cap k) : Set (Finset (W i))).PairwiseDisjoint id := by
  filter_upwards [hn.eventually (eventually_fresh k), deg, lists] with i th hd hL
  exact ⟨(clique_obstructions (R i) th hd hL (free i)).1, cliques_disjoint (R i) th hd hL (free i)⟩

/-- The two recalculated counts on the *actual* trimmed sequence have negligible
sum at the square scale. No bound on the number of vertices of smaller induced
subgraphs is used here. -/
theorem counts_limit (R : (i : ι) → SimpleGraph (W i)) {c C : ℝ}
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hm : Tendsto (fun i => (mass (R i) : ℝ) / invP (Fintype.card (W i))) l (𝓝 c))
    (counts : ∀ᶠ i in l, FlagTrim.Counts (R i) C) :
    Tendsto (fun i => let L := invL (Fintype.card (W i))
                      ((heavySum (R i) L : ℝ) + lowSquares (R i) L) / (Fintype.card (W i) : ℝ)^2)
      l (𝓝 0) := by
  let n (i : ι) : ℝ := Fintype.card (W i)
  have nr : Tendsto n l atTop := tendsto_natCast_atTop_atTop.comp hn
  have decay {a : ℝ} (ha : a < 1/2) :
      Tendsto (fun i => C * (mass (R i) : ℝ) * n i^a / (n i)^2) l (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp nr
    have h := (hm.const_mul C).mul ht
    rw [mul_zero] at h
    refine h.congr' ((nr.eventually_gt_atTop 0).mono fun i hi => ?_)
    change (C * (mass (R i) / n i^(3/2 : ℝ)))*(n i)^(-(1/2-a)) = _
    rw [show -(1/2-a) = 3/2+a-2 by ring, Real.rpow_sub hi, Real.rpow_add hi, Real.rpow_two]
    field_simp [(Real.rpow_pos_of_pos hi (3/2 : ℝ)).ne']
  have lim := (decay (a := 1/1000) (by norm_num)).add (decay (a := 1/4) (by norm_num))
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun _ => by dsimp only; positivity) ?_
  filter_upwards [counts] with i h
  have h' := (trimMoments_iff_counts (R i) C).2 h
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (add_le_add h'.heavy h'.squares) (sq_nonneg _)

/-- Peel the base on its *existing* Fin labels. This retains the whole blowup as
an ordinary subgraph, and makes the base literally free of both obstructions. -/
theorem peel_sequence (k : ℕ) (n m : ι → ℕ) (D : (i : ι) → SimpleGraph (Fin (m i)))
    (hn : Tendsto n l atTop) (hm : ∀ i, cap k * m i ≤ n i)
    (free : ∀ i, (H k).Free (blow (D i) (cap k)))
    (hd : Tendsto (fun i => (mass (blow (D i) (cap k)) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k)))) :
    ∃ E : (i : ι) → SimpleGraph (Fin (m i)),
      (∀ i, E i ≤ D i ∧ J.Free (E i) ∧ (cycleGraph 4).Free (E i)) ∧
      Tendsto (fun i => (mass (blow (E i) (cap k)) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k))) := by
  choose E hs hj h4 he using fun i => peel_of_free_blow k (D i) (free i)
  refine ⟨E, fun i => ⟨hs i, hj i, h4 i⟩, ?_⟩
  let A := (cap k)^2 * (2*converseDegree k)
  have hr : 0 < cap k := (by decide : 0 < 5).trans_le (five_le_cap k)
  have m_le (i) : m i ≤ n i := (Nat.le_mul_of_pos_left _ hr).trans (hm i)
  have gap (i) : mass (blow (D i) (cap k)) ≤ mass (blow (E i) (cap k)) + A * n i := by
    have loss := he i
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Fintype.card_fin] at loss
    change (D i).edgeFinset.card ≤ (E i).edgeFinset.card + converseDegree k * m i at loss
    have h := (Nat.mul_le_mul_left ((cap k)^2*2) loss).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (m_le i)) _))
    change mass (liftG _ _) ≤ mass (liftG _ _) + _
    rw [cluster_mass_liftG, cluster_mass_liftG, mass_eq, mass_eq]
    simpa only [A, Nat.mul_add, Nat.mul_assoc] using h
  have rel {i} : blow (E i) (cap k) ≤ blow (D i) (cap k) := fun _ _ h => hs i h
  let d i := (mass (blow (D i) (cap k)) : ℝ) - mass (blow (E i) (cap k))
  have pos (i) : 0 ≤ d i := sub_nonneg.mpr (Nat.cast_le.mpr (trim_mass_mono rel))
  have loss (i) : d i ≤ (A:ℝ)*n i := by
    have h : (mass (blow (D i) (cap k)) : ℝ) ≤ mass (blow (E i) (cap k)) + (A:ℝ)*n i := by exact_mod_cast gap i
    exact sub_le_iff_le_add'.mpr h
  have hl : Tendsto (fun i => d i / invP (n i)) l (𝓝 0) := by
    have nr := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hn
    have z := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp nr).const_mul (A:ℝ)
    rw [mul_zero] at z
    refine squeeze_zero' (.of_forall fun i => div_nonneg (pos _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ z
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have hp : 0 < (n i:ℝ) := Nat.cast_pos.mpr hi
    calc
      _ ≤ (A:ℝ) * n i / invP (n i) := div_le_div_of_nonneg_right (loss _) (Real.rpow_nonneg hp.le _)
      _ = (A:ℝ) * (n i:ℝ)^(-(1/2):ℝ) := by
        rw [invP, mul_div_assoc, show -(1/2:ℝ) = 1-3/2 by norm_num, Real.rpow_sub hp, Real.rpow_one]
  simpa only [d, sub_div, sub_sub_cancel, sub_zero] using hd.sub hl

/-- Turn eventual blowup witnesses into literal subgraphs at every index (an empty
base suffices off the eventual set), then peel without changing the limiting mass.
Neither a base order asymptotic nor minimum degree in the input is required. -/
theorem free_bases_of_critical_blowups (k : ℕ) (G : (i : ι) → SimpleGraph (W i))
    (free : ∀ i, (H k).Free (G i)) (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (m : ι → ℕ) (D : (i : ι) → SimpleGraph (Fin (m i)))
    (cont : ∀ᶠ i in l, cap k * m i ≤ Fintype.card (W i) ∧ blow (D i) (cap k) ⊑ G i)
    (hd : Tendsto (fun i => (mass (blow (D i) (cap k)) : ℝ) / invP (Fintype.card (W i))) l (𝓝 (Real.sqrt (cap k)))) :
    ∃ q : ι → ℕ, ∃ E : (i : ι) → SimpleGraph (Fin (q i)),
      (∀ i, cap k * q i ≤ Fintype.card (W i) ∧ blow (E i) (cap k) ⊑ G i ∧
        (H k).Free (blow (E i) (cap k)) ∧ J.Free (E i) ∧ (cycleGraph 4).Free (E i)) ∧
      Tendsto (fun i => (mass (blow (E i) (cap k)) : ℝ) / invP (Fintype.card (W i))) l (𝓝 (Real.sqrt (cap k))) := by
  let valid (i : ι) := cap k * m i ≤ Fintype.card (W i) ∧ blow (D i) (cap k) ⊑ G i
  have fill (i : ι) : ∃ q : ℕ, ∃ B : SimpleGraph (Fin q),
      cap k * q ≤ Fintype.card (W i) ∧ blow B (cap k) ⊑ G i ∧
      (valid i → mass (blow B (cap k)) = mass (blow (D i) (cap k))) := by
    by_cases h : valid i
    · exact ⟨m i,D i,h.1,h.2,fun _ => rfl⟩
    · exact ⟨0,⊥,by simp,IsContained.of_isEmpty,fun v => (h v).elim⟩
  choose q B hq hB keep using fill
  have hlim : Tendsto (fun i => (mass (blow (B i) (cap k)) : ℝ) / invP (Fintype.card (W i))) l (𝓝 (Real.sqrt (cap k))) :=
    hd.congr' <| cont.mono fun i h => by simp only [keep i h]
  obtain ⟨E,hE,lim⟩ := peel_sequence k _ q B hn hq (fun i hf => free i (hf.trans (hB i))) hlim
  refine ⟨q,E,fun i => ?_,lim⟩
  have sub : blow (E i) (cap k) ⊑ G i := (hB i).mono_left (fun _ _ e => (hE i).1 e)
  exact ⟨hq i,sub,fun h => free i (h.trans sub),(hE i).2⟩

/-- A genuine complete `cap k`-fold blowup contained in each original host, with
base order at most the original order divided by `cap k`. The bases avoid both
ordinary obstructions after peeling; the asymptotic refers to the *retained*
directed mass at the *original* orders. -/
def Recovered (k : ℕ) (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i))) (l : Filter ι) : Prop :=
  ∃ q : ι → ℕ, ∃ D : (i : ι) → SimpleGraph (Fin (q i)),
    (∀ i, cap k * q i ≤ n i ∧ blow (D i) (cap k) ⊑ G i ∧
      (H k).Free (blow (D i) (cap k)) ∧ J.Free (D i) ∧ (cycleGraph 4).Free (D i)) ∧
    Tendsto (fun i => (mass (blow (D i) (cap k)) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k)))

theorem Recovered.mono {k : ℕ} {n : ι → ℕ} {G A : (i : ι) → SimpleGraph (Fin (n i))}
    (h : Recovered k n A l) (sub : ∀ i, A i ≤ G i) : Recovered k n G l := by
  obtain ⟨q,D,hD,lim⟩ := h
  exact ⟨q,D,fun i => ⟨(hD i).1, (hD i).2.1.mono_right (sub i), (hD i).2.2⟩,lim⟩

/-- **The trimmed structural inverse**, directly in terms of the two recalculated
counts. The only charge hypothesis is their normalized sum tending to zero. All
clique hypotheses and fresh thresholds follow from freeness and the trim caps. -/
theorem of_trimmed_moments (k : ℕ) (n : ι → ℕ) (R : (i : ι) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n l atTop) (free : ∀ i, (H k).Free (R i))
    (deg : ∀ᶠ i in l, (R i).maxDegree ≤ invD (n i))
    (lists : ∀ᶠ i in l, ∀ x v, (R i).Adj x v → h (R i) (invL (n i)) x v ≤ invK (n i))
    (mom : Tendsto (fun i => ((heavySum (R i) (invL (n i)) : ℝ) + lowSquares (R i) (invL (n i))) / (n i : ℝ)^2) l (𝓝 0))
    (lim : Tendsto (fun i => (mass (R i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k)))) :
    Recovered k n R l := by
  let r := cap k
  have hr : 0 < r := (by decide : 0 < 5).trans_le (five_le_cap k)
  have hn' : Tendsto (fun i => Fintype.card (Fin (n i))) l atTop := by simpa only [Fintype.card_fin] using hn
  have obs := eventually_obstructions k R hn' free (by simpa only [Fintype.card_fin] using deg)
    (by simpa only [Fintype.card_fin] using lists)
  simp only [Fintype.card_fin] at obs
  obtain ⟨m,D,massD,sub⟩ := inv_end n R r hr hn lim mom lists
    (obs.mono fun _ x => x.1) (obs.mono fun _ x => x.2)
  have sub' : ∀ᶠ i in l, cap k * m i ≤ Fintype.card (Fin (n i)) ∧ blow (D i) r ⊑ R i :=
    sub.mono fun _ hi => ⟨by simpa only [Fintype.card_fin] using hi.2, hi.1⟩
  have limD : Tendsto (fun i => (mass (liftG (D i) r) : ℝ) / invP (Fintype.card (Fin (n i)))) l (𝓝 (Real.sqrt r)) := by
    simpa only [Fintype.card_fin, cluster_mass_liftG] using massD
  simpa only [Recovered, Fintype.card_fin] using
    free_bases_of_critical_blowups k R free hn' m D sub' limD

/-- Count-controlled trimmed hosts, using the public `FlagTrim.Counts` interface.
The bounds are only needed eventually. -/
theorem of_trimmed (k : ℕ) (n : ι → ℕ) (R : (i : ι) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n l atTop) (free : ∀ i, (H k).Free (R i))
    (deg : ∀ᶠ i in l, (R i).maxDegree ≤ invD (n i))
    (lists : ∀ᶠ i in l, ∀ x v, (R i).Adj x v → h (R i) (invL (n i)) x v ≤ invK (n i))
    {C : ℝ} (counts : ∀ᶠ i in l, FlagTrim.Counts (R i) C)
    (lim : Tendsto (fun i => (mass (R i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k)))) :
    Recovered k n R l := by
  apply of_trimmed_moments k n R hn free deg lists _ lim
  simpa only [Fintype.card_fin] using counts_limit R (by simpa only [Fintype.card_fin] using hn)
    (by simpa only [Fintype.card_fin] using lim) counts

/-- Hereditary counts suffice before trimming. No degree cap, list cap, or
charge bound is assumed for the original hosts. -/
theorem of_counts (k : ℕ) (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n l atTop) (free : ∀ i, (H k).Free (G i))
    {C : ℝ} (hC : 0 ≤ C) (counts : ∀ᶠ i in l, ∀ B ≤ G i, FlagTrim.Counts B C)
    (lim : Tendsto (fun i => (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k)))) :
    Recovered k n G l := by
  let R i := FlagTrim.coarse (G i)
  have limR := (FlagTrim.coarse_asymptotics G hC (by simpa only [Fintype.card_fin] using hn)
    (c := Real.sqrt (cap k)) (by simpa only [Fintype.card_fin, invP, mass_eq_trim] using lim) counts).1
  have hR := of_trimmed k n R hn (fun i => FlagTrim.coarse_free (free i))
    (.of_forall fun i => by simpa only [Fintype.card_fin] using coarse_degree_cap (G i))
    (.of_forall fun i x v h => by simpa only [Fintype.card_fin] using coarse_list_cap (G i) x v h)
    (counts.mono fun i hc => hc _ (FlagTrim.coarse_le _))
    (by simpa only [Fintype.card_fin, invP, mass_eq_trim, R] using limR)
  exact hR.mono fun _ => FlagTrim.coarse_le _

/-- Convert the usual undirected critical coefficient to the directed mass coefficient. -/
theorem mass_peak_of_edges (k : ℕ) (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (lim : Tendsto (fun i => ((G i).edgeFinset.card : ℝ) / (n i : ℝ)^(3/2:ℝ)) l (𝓝 (Real.sqrt (cap k)/2))) :
    Tendsto (fun i => (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt (cap k))) := by
  simpa only [mass_eq, Nat.cast_mul, Nat.cast_ofNat, invP, mul_div_assoc, show 2 * (Real.sqrt (cap k) / 2) = Real.sqrt (cap k) by ring] using
    lim.const_mul (2:ℝ)

/-- Undirected normalization used by the lower bound and midpoint host construction. -/
theorem of_counts_edges (k : ℕ) (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n l atTop) (free : ∀ i, (H k).Free (G i))
    {C : ℝ} (hC : 0 ≤ C) (counts : ∀ᶠ i in l, ∀ B ≤ G i, FlagTrim.Counts B C)
    (edges : Tendsto (fun i => ((G i).edgeFinset.card : ℝ) / (n i : ℝ)^(3/2:ℝ)) l (𝓝 (Real.sqrt (cap k)/2))) :
    Recovered k n G l := of_counts k n G hn free hC counts (mass_peak_of_edges k n G edges)

end Sequences
end FlagInverse
