import Submission.TreeBranching

/-!
# Voronoi-Tree Odd-Cycle Lemma and Distance Layers

This file defines vertex balls `ballSet Γ R D` and layer distances `layerDist Γ R v`, and proves
the Voronoi-Tree Odd-Cycle Lemma: if the `D`-ball around a finite set `R` is not bipartite, then
`Γ` contains an odd cycle of length at most `(2 * D + 1) * R.card`.
-/

open SimpleGraph

namespace Erdos74Disproof

/-- The `D`-ball around `R` in `Γ`. -/
def ballSet {V : Type*} (Γ : SimpleGraph V) (R : Finset V) (D : ℕ) : Set V :=
  {v : V | ∃ w ∈ R, Γ.edist w v ≤ D}

lemma mem_ballSet_self {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {w : V}
    (hw : w ∈ R) (D : ℕ) : w ∈ ballSet Γ R D :=
  ⟨w, hw, by simp⟩

lemma ballSet_mono {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    ballSet Γ R D₁ ⊆ ballSet Γ R D₂ := fun _ ⟨w, hw, hle⟩ =>
  ⟨w, hw, hle.trans (ENat.natCast_le_natCast.mpr h)⟩

lemma mem_ballSet_succ_of_adj {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {u v : V} {D : ℕ}
    (hu : u ∈ ballSet Γ R D) (hadj : Γ.Adj u v) : v ∈ ballSet Γ R (D + 1) := by
  obtain ⟨w, hw, hle⟩ := hu
  refine ⟨w, hw, ?_⟩
  have htri : Γ.edist w v ≤ Γ.edist w u + Γ.edist u v := SimpleGraph.edist_triangle
  have huv : Γ.edist u v = 1 := edist_eq_one_iff_adj.mpr hadj
  rw [huv] at htri
  have hadd : (D : ℕ∞) + 1 = ((D + 1 : ℕ) : ℕ∞) := by simp
  exact htri.trans (hadd ▸ add_le_add hle le_rfl)

lemma reachable_of_mem_ballSet {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {v : V} {D : ℕ}
    (hv : v ∈ ballSet Γ R D) : ∃ w ∈ R, Γ.Reachable w v := by
  obtain ⟨w, hw, hle⟩ := hv
  refine ⟨w, hw, reachable_of_edist_ne_top ?_⟩
  intro htop
  rw [htop] at hle
  exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top D)).not_ge hle

/-- Distance from `R` to `v` in `Γ` (returns `0` if `v` is not reachable from `R`). -/
noncomputable def layerDist {V : Type*} (Γ : SimpleGraph V) (R : Finset V) (v : V) : ℕ := by
  classical
  exact if h : ∃ D : ℕ, v ∈ ballSet Γ R D then Nat.find h else 0

lemma mem_ballSet_layerDist {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {v : V}
    (hreach : ∃ w ∈ R, Γ.Reachable w v) : v ∈ ballSet Γ R (layerDist Γ R v) := by
  classical
  obtain ⟨w, hw, hr⟩ := hreach
  have hex : ∃ D : ℕ, v ∈ ballSet Γ R D := by
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    refine ⟨p.length, w, hw, ?_⟩
    exact edist_le p
  unfold layerDist
  rw [dif_pos hex]
  exact Nat.find_spec hex

lemma layerDist_le_iff {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {v : V} {D : ℕ} :
    v ∈ ballSet Γ R D ↔ (∃ w ∈ R, Γ.Reachable w v) ∧ layerDist Γ R v ≤ D := by
  classical
  constructor
  · intro hv
    refine ⟨reachable_of_mem_ballSet hv, ?_⟩
    have hex : ∃ D' : ℕ, v ∈ ballSet Γ R D' := ⟨D, hv⟩
    unfold layerDist
    rw [dif_pos hex]
    exact Nat.find_min' hex hv
  · rintro ⟨hr, hle⟩
    exact ballSet_mono hle (mem_ballSet_layerDist hr)

lemma layerDist_eq_zero_iff {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {v : V}
    (hreach : ∃ w ∈ R, Γ.Reachable w v) : layerDist Γ R v = 0 ↔ v ∈ R := by
  constructor
  · intro h0
    have hb := mem_ballSet_layerDist hreach
    rw [h0] at hb
    obtain ⟨w, hw, hle⟩ := hb
    have h0' : Γ.edist w v = 0 := le_antisymm (by simpa using hle) bot_le
    rw [edist_eq_zero_iff] at h0'
    exact h0' ▸ hw
  · intro hv
    have hb := (@layerDist_le_iff V Γ R v 0).mp (mem_ballSet_self hv 0)
    omega

lemma layerDist_le_add_one_of_adj {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {u v : V}
    (hreach : ∃ w ∈ R, Γ.Reachable w u) (hadj : Γ.Adj u v) :
    layerDist Γ R v ≤ layerDist Γ R u + 1 := by
  have hu := mem_ballSet_layerDist hreach
  have hv := mem_ballSet_succ_of_adj hu hadj
  exact (layerDist_le_iff.mp hv).2

lemma layerDist_eq_succ_predecessor {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {v : V}
    (hreach : ∃ w ∈ R, Γ.Reachable w v) (hpos : 0 < layerDist Γ R v) :
    ∃ u : V, Γ.Adj u v ∧ layerDist Γ R u + 1 = layerDist Γ R v := by
  have hb := mem_ballSet_layerDist hreach
  obtain ⟨w, hw, hle⟩ := hb
  have hne : Γ.edist w v ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)).not_ge hle
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  have hp_pos : 0 < p.length := by
    by_contra hp0
    have hpz : p.length = 0 := by omega
    rw [hpz] at hp
    have heq : w = v := by simpa [edist_eq_zero_iff] using hp.symm
    have h0 := (layerDist_eq_zero_iff hreach).mpr (heq ▸ hw)
    omega
  have hp_le : p.length ≤ layerDist Γ R v := by
    have : (p.length : ℕ∞) ≤ layerDist Γ R v := hp ▸ hle
    exact ENat.natCast_le_natCast.mp this
  let u := p.penultimate
  have hpnnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hp_pos
  have hadj : Γ.Adj u v := p.adj_penultimate hpnnil
  have hpu_len : p.dropLast.length = p.length - 1 := p.length_dropLast
  have hu_ball : u ∈ ballSet Γ R (layerDist Γ R v - 1) := by
    refine ⟨w, hw, ?_⟩
    have hed : Γ.edist w u ≤ p.dropLast.length := edist_le p.dropLast
    rw [hpu_len] at hed
    have hle1 : (p.length - 1 : ℕ∞) ≤ ((layerDist Γ R v - 1 : ℕ) : ℕ∞) := by
      exact ENat.natCast_le_natCast.mpr (Nat.sub_le_sub_right hp_le 1)
    exact hed.trans (by simpa using hle1)
  have hu_le : layerDist Γ R u ≤ layerDist Γ R v - 1 := (layerDist_le_iff.mp hu_ball).2
  have hu_reach : ∃ w' ∈ R, Γ.Reachable w' u := reachable_of_mem_ballSet hu_ball
  have hv_le : layerDist Γ R v ≤ layerDist Γ R u + 1 :=
    layerDist_le_add_one_of_adj hu_reach hadj
  refine ⟨u, hadj, ?_⟩
  omega

/-- If every vertex of `Γ` is reachable from `R`, and no vertex lies at layer distance `d`
(`1 ≤ d`), then every vertex lies at layer distance `< d`. -/
lemma layerDist_lt_of_layer_empty {V : Type*} {Γ : SimpleGraph V} {R : Finset V} {d : ℕ}
    (hd : 1 ≤ d) (hreach : ∀ v : V, ∃ w ∈ R, Γ.Reachable w v)
    (hempty : ∀ v : V, layerDist Γ R v ≠ d) :
    ∀ v : V, layerDist Γ R v < d := by
  classical
  by_contra hall
  push Not at hall
  have hex : ∃ m : ℕ, ∃ v : V, d ≤ layerDist Γ R v ∧ layerDist Γ R v = m := by
    obtain ⟨v, hv⟩ := hall
    exact ⟨layerDist Γ R v, v, hv, rfl⟩
  let m := Nat.find hex
  obtain ⟨v, hvge, hvm⟩ := Nat.find_spec hex
  have hvne : layerDist Γ R v ≠ d := hempty v
  have hvgt : d < layerDist Γ R v := lt_of_le_of_ne hvge hvne.symm
  have hvpos : 0 < layerDist Γ R v := lt_of_lt_of_le hd hvge
  obtain ⟨u, _, hu_eq⟩ := layerDist_eq_succ_predecessor (hreach v) hvpos
  have huge : d ≤ layerDist Γ R u := by omega
  have hmle : m ≤ layerDist Γ R u := Nat.find_min' hex ⟨u, huge, rfl⟩
  omega

/- Voronoi-Tree Odd-Cycle Lemma -/

private def xorBool (a b : Bool) : Bool := a != b

private lemma xorBool_not_left (a b : Bool) : xorBool (!a) b = !(xorBool a b) := by
  cases a <;> cases b <;> rfl

private lemma bool_not_inj {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma odd_add_iff_ne {a b : ℕ} {p q r : Bool}
    (ha : Odd a ↔ p ≠ q) (hb : Odd b ↔ q ≠ r) : Odd (a + b) ↔ p ≠ r := by
  rw [Nat.odd_iff] at ha hb ⊢
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
    cases p <;> cases q <;> cases r <;> simp_all <;> omega

/-- **Voronoi-Tree Odd-Cycle Lemma**: If the `D`-ball around a finite set `R` in `Γ` is not
bipartite, then `Γ` contains an odd cycle of length at most `(2 * D + 1) * R.card`. -/
theorem voronoi_tree_odd_cycle {V : Type*} (Γ : SimpleGraph V) (R : Finset V) (D : ℕ)
    (hnb : ¬ (Γ.induce (ballSet Γ R D)).IsBipartite) :
    ∃ (a : V) (c : Γ.Walk a a), c.IsCycle ∧ Odd c.length ∧ c.length ≤ (2 * D + 1) * R.card := by
  classical
  let B := ballSet Γ R D
  let RSub := {w : V // w ∈ R}
  let BSub := {v : V // v ∈ B}
  have hroot_ex : ∀ v : BSub, ∃ (w : RSub) (p : Γ.Walk w.1 v.1), p.length ≤ D := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw, hle⟩ := hv
    have hne : Γ.edist w v ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top D)).not_ge hle
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    refine ⟨⟨w, hw⟩, p, ?_⟩
    have : (p.length : ℕ∞) ≤ D := hp ▸ hle
    exact ENat.natCast_le_natCast.mp this
  let ρ : BSub → RSub := fun v => Classical.choose (hroot_ex v)
  let pWalk : ∀ v : BSub, Γ.Walk (ρ v).1 v.1 := fun v =>
    Classical.choose (Classical.choose_spec (hroot_ex v))
  have hpLen : ∀ v : BSub, (pWalk v).length ≤ D := fun v =>
    Classical.choose_spec (Classical.choose_spec (hroot_ex v))
  let π : BSub → Bool := fun v => decide (Odd (pWalk v).length)
  let Q : SimpleGraph (RSub × Bool) :=
    { Adj := fun x y => x ≠ y ∧ ∃ (u v : BSub), Γ.Adj u.1 v.1 ∧
        ρ u = x.1 ∧ ρ v = y.1 ∧ (xorBool x.2 (π u)) ≠ (xorBool y.2 (π v))
      symm := ⟨fun x y ⟨hne, u, v, hadj, hru, hrv, hxor⟩ =>
        ⟨hne.symm, v, u, hadj.symm, hrv, hru, hxor.symm⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  by_cases hreach : ∃ r : RSub, Q.Reachable (r, false) (r, true)
  · have hex_walk : ∃ k : ℕ, ∃ (r : RSub) (q : Q.Walk (r, false) (r, true)), q.length = k := by
      obtain ⟨r, hr⟩ := hreach
      obtain ⟨q⟩ := hr
      exact ⟨q.length, r, q, rfl⟩
    let m := Nat.find hex_walk
    obtain ⟨a, q, hqlen⟩ := Nat.find_spec hex_walk
    have hq_min : ∀ (r : RSub) (w : Q.Walk (r, false) (r, true)), m ≤ w.length :=
      fun r w => Nat.find_min' hex_walk ⟨r, w, rfl⟩
    have hq_path : q.IsPath := by
      have hlen_le : q.length ≤ q.bypass.length := hqlen ▸ hq_min a q.bypass
      rw [← Walk.bypass_eq_self_of_length_le_length_bypass q hlen_le]
      exact q.bypass_isPath
    let l : List RSub := q.support.dropLast.map Prod.fst
    have hl_len : l.length = m := by
      dsimp [l]
      rw [List.length_map, List.length_dropLast, q.length_support, Nat.add_sub_cancel, hqlen]
    have hl_nodup : l.Nodup := by
      rw [List.nodup_iff_getElem?_ne_getElem?]
      intro i j hij hjlt heq
      have hilt : i < m := by omega
      have hjl : j < q.support.dropLast.length := by
        rw [List.length_dropLast, q.length_support, Nat.add_sub_cancel, hqlen]
        omega
      have hil : i < q.support.dropLast.length := by omega
      rw [List.getElem?_eq_getElem (by omega : i < l.length),
          List.getElem?_eq_getElem (by omega : j < l.length), Option.some_inj] at heq
      have hget_i : (q.getVert i).1 = l[i] := by
        dsimp [l]
        rw [List.getElem_map, List.getElem_dropLast hil,
            q.getVert_eq_support_getElem (by omega)]
      have hget_j : (q.getVert j).1 = l[j] := by
        dsimp [l]
        rw [List.getElem_map, List.getElem_dropLast hjl,
            q.getVert_eq_support_getElem (by omega)]
      have hfst_eq : (q.getVert i).1 = (q.getVert j).1 := hget_i.trans (heq.trans hget_j.symm)
      by_cases hsnd : (q.getVert i).2 = (q.getVert j).2
      · have hv_eq : q.getVert i = q.getVert j := Prod.ext hfst_eq hsnd
        have hij_eq := hq_path.getVert_injOn (by simp; omega) (by simp; omega) hv_eq
        omega
      · let r := (q.getVert i).1
        let subW : Q.Walk (q.getVert i) (q.getVert j) :=
          ((q.take j).drop i).copy (by rw [Walk.take_getVert, Nat.min_eq_right hij.le]) rfl
        have hsub_len : subW.length = j - i := by
          dsimp [subW]
          rw [Walk.length_copy, Walk.drop_length, Walk.take_length,
            Nat.min_eq_left (by omega)]
        have hlt_m : subW.length < m := by omega
        cases hb_i : (q.getVert i).2 <;> cases hb_j : (q.getVert j).2
        · exact hsnd (hb_i.trans hb_j.symm)
        · have hi_eq : q.getVert i = (r, false) := Prod.ext rfl hb_i
          have hj_eq : q.getVert j = (r, true) := Prod.ext hfst_eq.symm hb_j
          let w' : Q.Walk (r, false) (r, true) := subW.copy hi_eq hj_eq
          have hw'len : m ≤ w'.length := hq_min r w'
          rw [Walk.length_copy] at hw'len
          omega
        · have hi_eq : q.getVert i = (r, true) := Prod.ext rfl hb_i
          have hj_eq : q.getVert j = (r, false) := Prod.ext hfst_eq.symm hb_j
          let w' : Q.Walk (r, false) (r, true) := subW.reverse.copy hj_eq hi_eq
          have hw'len : m ≤ w'.length := hq_min r w'
          rw [Walk.length_copy, Walk.length_reverse] at hw'len
          omega
        · exact hsnd (hb_i.trans hb_j.symm)
    have hm_le : m ≤ R.card := by
      have hcard_l : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl_nodup
      have hsub_univ : l.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hle_R : l.toFinset.card ≤ Fintype.card RSub :=
        (Finset.card_le_card hsub_univ).trans (by simp)
      have hRcard : Fintype.card RSub = R.card := Fintype.card_coe R
      omega
    have h_lift : ∀ {x y : RSub × Bool} (w : Q.Walk x y),
        ∃ γ : Γ.Walk x.1.1 y.1.1,
          γ.length ≤ (2 * D + 1) * w.length ∧ (Odd γ.length ↔ x.2 ≠ y.2) := by
      intro x y w
      induction w with
      | nil =>
        refine ⟨Walk.nil, by simp, by simp⟩
      | @cons x z y hadj w' ih =>
        obtain ⟨γ', hγ'len, hγ'odd⟩ := ih
        obtain ⟨_, u, v, huv, hru, hrv, hxor⟩ := hadj
        have hpu : (pWalk u).length ≤ D := hpLen u
        have hpv : (pWalk v).length ≤ D := hpLen v
        let seg : Γ.Walk x.1.1 z.1.1 :=
          (((pWalk u).copy (congrArg Subtype.val hru) rfl).concat huv).append
            (((pWalk v).copy (congrArg Subtype.val hrv) rfl).reverse)
        have hseg_len : seg.length = (pWalk u).length + 1 + (pWalk v).length := by
          dsimp [seg]
          simp [Walk.length_append, Walk.length_concat, Walk.length_reverse, Walk.length_copy]
        have hseg_le : seg.length ≤ 2 * D + 1 := by omega
        have hseg_odd : Odd seg.length ↔ x.2 ≠ z.2 := by
          have hparity : Odd seg.length ↔ (π u = π v) := by
            rw [hseg_len]
            dsimp only [π]
            rw [Nat.odd_iff]
            rcases Nat.mod_two_eq_zero_or_one (pWalk u).length with hu | hu <;>
              rcases Nat.mod_two_eq_zero_or_one (pWalk v).length with hv | hv <;>
              simp [Nat.odd_iff, hu, hv] <;> omega
          rw [hparity]
          cases hx2 : x.2 <;> cases hz2 : z.2 <;> cases hpu2 : π u <;> cases hpv2 : π v <;>
            rw [hx2, hz2, hpu2, hpv2] at hxor <;> simp [xorBool] at hxor ⊢
        refine ⟨seg.append γ', ?_, ?_⟩
        · rw [Walk.length_append, Walk.length_cons]
          nlinarith
        · rw [Walk.length_append]
          exact odd_add_iff_ne hseg_odd hγ'odd
    obtain ⟨γ, hγlen, hγodd⟩ := h_lift q
    have hoddγ : Odd γ.length := hγodd.mpr (by simp)
    have hγ_le : γ.length ≤ (2 * D + 1) * R.card := by
      have h1 : (2 * D + 1) * q.length ≤ (2 * D + 1) * R.card :=
        Nat.mul_le_mul_left _ (hqlen.symm ▸ hm_le)
      exact hγlen.trans h1
    obtain ⟨v₀, c, hc, hcodd, hclen, _, _⟩ :=
      exists_isCycle_odd_of_walk_odd γ.length γ rfl hoddγ
    exact ⟨v₀, c, hc, hcodd, hclen.trans hγ_le⟩
  · push Not at hreach
    exfalso
    apply hnb
    let eR : RSub ≃ Fin R.card := (Fintype.equivFinOfCardEq (Fintype.card_coe R))
    let flipV : RSub × Bool → RSub × Bool := fun x => (x.1, !x.2)
    let flipHom : Q →g Q :=
      ⟨flipV, by
        rintro x y ⟨hne, u, v, hadj, hru, hrv, hxor⟩
        refine ⟨fun h => ?_, u, v, hadj, hru, hrv, ?_⟩
        · apply hne
          dsimp only [flipV] at h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext h1 (bool_not_inj h2)
        · dsimp only [flipV]
          rw [xorBool_not_left, xorBool_not_left]
          exact fun heq => hxor (bool_not_inj heq)⟩
    let flipC : Q.ConnectedComponent → Q.ConnectedComponent := ConnectedComponent.map flipHom
    have hflipC_mk : ∀ x, flipC (Q.connectedComponentMk x) = Q.connectedComponentMk (flipV x) :=
      fun x => ConnectedComponent.map_mk flipHom x
    have hflipC_invol : ∀ C : Q.ConnectedComponent, flipC (flipC C) = C := by
      intro C
      induction C using ConnectedComponent.ind with | _ x =>
      rw [hflipC_mk, hflipC_mk]
      simp [flipV]
    have hC_ex : ∀ C : Q.ConnectedComponent,
        ∃ i : ℕ, ∃ (h : i < R.card) (b : Bool),
          Q.connectedComponentMk (eR.symm ⟨i, h⟩, b) = C := by
      intro C
      induction C using ConnectedComponent.ind with | _ x =>
      refine ⟨(eR x.1).val, (eR x.1).isLt, x.2, ?_⟩
      simp
    let minIdx : Q.ConnectedComponent → ℕ := fun C => Nat.find (hC_ex C)
    have hminIdx_flip : ∀ C : Q.ConnectedComponent, minIdx (flipC C) = minIdx C := by
      have hle : ∀ C : Q.ConnectedComponent, minIdx (flipC C) ≤ minIdx C := by
        intro C
        obtain ⟨h, b, hb⟩ := Nat.find_spec (hC_ex C)
        have hb' : Q.connectedComponentMk (eR.symm ⟨Nat.find (hC_ex C), h⟩, !b) = flipC C := by
          calc Q.connectedComponentMk (eR.symm ⟨Nat.find (hC_ex C), h⟩, !b)
              = Q.connectedComponentMk (flipV (eR.symm ⟨Nat.find (hC_ex C), h⟩, b)) := rfl
            _ = flipC (Q.connectedComponentMk (eR.symm ⟨Nat.find (hC_ex C), h⟩, b)) :=
                (hflipC_mk _).symm
            _ = flipC C := congrArg flipC hb
        exact Nat.find_min' (hC_ex (flipC C)) ⟨h, !b, hb'⟩
      intro C
      apply le_antisymm (hle C)
      conv_lhs => rw [← hflipC_invol C]
      exact hle (flipC C)
    let inS : Q.ConnectedComponent → Prop := fun C =>
      ∃ h : minIdx C < R.card, Q.connectedComponentMk (eR.symm ⟨minIdx C, h⟩, false) = C
    have hinS_flip : ∀ C : Q.ConnectedComponent, inS (flipC C) ↔ ¬ inS C := by
      intro C
      constructor
      · rintro ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
        have h_eq : (⟨minIdx (flipC C), h₁⟩ : Fin R.card) = ⟨minIdx C, h₂⟩ :=
          Fin.ext (hminIdx_flip C)
        rw [h_eq] at heq₁
        have hmk₁ : Q.connectedComponentMk (eR.symm ⟨minIdx C, h₂⟩, false) = C := heq₂
        have hmk₂ : Q.connectedComponentMk (eR.symm ⟨minIdx C, h₂⟩, true) = C := by
          have h1 := congrArg flipC heq₁
          rw [hflipC_invol, hflipC_mk] at h1
          exact h1
        have hr : Q.Reachable (eR.symm ⟨minIdx C, h₂⟩, false)
            (eR.symm ⟨minIdx C, h₂⟩, true) :=
          ConnectedComponent.exact (hmk₁.trans hmk₂.symm)
        exact hreach _ hr
      · intro hnot
        obtain ⟨h, b, hb⟩ := Nat.find_spec (hC_ex C)
        cases b
        · exact (hnot ⟨h, hb⟩).elim
        · have hle : minIdx (flipC C) < R.card := by rw [hminIdx_flip]; exact h
          refine ⟨hle, ?_⟩
          have h_eq : (⟨minIdx (flipC C), hle⟩ : Fin R.card) = ⟨minIdx C, h⟩ :=
            Fin.ext (hminIdx_flip C)
          rw [h_eq]
          have h1 := congrArg flipC hb
          rw [hflipC_mk] at h1
          dsimp only [flipV] at h1
          simp only [Bool.not_true] at h1
          dsimp only [minIdx]
          exact h1
    let s : RSub → Bool := fun r => decide (inS (Q.connectedComponentMk (r, true)))
    have hinS_iff : ∀ (r : RSub) (b : Bool),
        inS (Q.connectedComponentMk (r, b)) ↔ b = s r := by
      intro r b
      cases b
      · have hfl : flipC (Q.connectedComponentMk (r, true)) = Q.connectedComponentMk (r, false) := by
          rw [hflipC_mk]
          rfl
        rw [← hfl, hinS_flip]
        dsimp only [s]
        simp
      · simp [s]
    let c2 : BSub → Fin 2 := fun v =>
      if xorBool (s (ρ v)) (π v) then 1 else 0
    refine ⟨Coloring.mk c2 ?_⟩
    rintro u v huv hEq
    have hadj_uv : Γ.Adj u.1 v.1 := huv
    have hxor_eq : xorBool (s (ρ u)) (π u) = xorBool (s (ρ v)) (π v) := by
      dsimp only [c2] at hEq
      cases hx : xorBool (s (ρ u)) (π u) <;> cases hy : xorBool (s (ρ v)) (π v) <;>
        rw [hx, hy] at hEq <;> simp at hEq ⊢
    have hxor_ne : xorBool (s (ρ u)) (π u) ≠ xorBool (!(s (ρ v))) (π v) := by
      rw [xorBool_not_left, ← hxor_eq]
      cases xorBool (s (ρ u)) (π u) <;> decide
    have hne_pair : (ρ u, s (ρ u)) ≠ (ρ v, !(s (ρ v))) := by
      intro heq
      have hfst : ρ u = ρ v := congrArg Prod.fst heq
      have hsnd : s (ρ u) = !(s (ρ v)) := congrArg Prod.snd heq
      rw [hfst] at hsnd
      cases hs : s (ρ v) <;> rw [hs] at hsnd <;> simp at hsnd
    have hadjQ : Q.Adj (ρ u, s (ρ u)) (ρ v, !(s (ρ v))) :=
      ⟨hne_pair, u, v, hadj_uv, rfl, rfl, hxor_ne⟩
    have hcomp : Q.connectedComponentMk (ρ u, s (ρ u)) =
        Q.connectedComponentMk (ρ v, !(s (ρ v))) := ConnectedComponent.sound hadjQ.reachable
    have h1 : inS (Q.connectedComponentMk (ρ u, s (ρ u))) := (hinS_iff (ρ u) (s (ρ u))).mpr rfl
    have h2 : ¬ inS (Q.connectedComponentMk (ρ v, !(s (ρ v)))) := by
      rw [hinS_iff (ρ v) (!(s (ρ v)))]
      cases s (ρ v) <;> decide
    exact h2 (hcomp ▸ h1)

end Erdos74Disproof

