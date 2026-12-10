import Submission.DenseCore
import Submission.BalancedUnion
import Submission.RegularizeAnalytic

/-! Finite selection and averaging steps for almost-regularization. -/

namespace Erdos571
namespace Regularization

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_top_set (w : V → ℕ) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ B : Finset V, B.card = k ∧ ∀ x ∈ B, ∀ y ∉ B, w y ≤ w x := by
  classical
  obtain ⟨B, hB, hmax⟩ := exists_max_image (univ.powersetCard k)
    (fun S : Finset V => ∑ v ∈ S, w v)
    (powersetCard_nonempty.mpr (by simpa using hk))
  have hBk : B.card = k := (mem_powersetCard.mp hB).2
  refine ⟨B, hBk, ?_⟩
  intro x hx y hy
  have hy' : y ∉ B.erase x := fun h => hy (mem_of_mem_erase h)
  have hpos : 0 < B.card := card_pos.mpr ⟨x, hx⟩
  have hswap : insert y (B.erase x) ∈ univ.powersetCard k := by
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem hy', card_erase_of_mem hx]
    omega
  have h := hmax _ hswap
  rw [sum_insert hy'] at h
  have he := sum_erase_add B w hx
  omega

lemma exists_small_fibers (p k : ℕ) (h : Fintype.card V ≤ p * k) :
    ∃ f : V → Fin p, ∀ i, (univ.filter (fun v => f v = i)).card ≤ k := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin p × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨fun v => (e v).1, ?_⟩
  intro i
  let g : {v : V // (e v).1 = i} → Fin k := fun v => (e v).2
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    apply Prod.ext
    · exact x.2.trans y.2.symm
    · exact hxy
  have hc := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_subtype, Fintype.card_fin] using hc

/-- Ambient edges of the subgraph induced by a finite vertex set. -/
def edgesOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ S.sym2

@[simp] lemma mem_edgesOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (e : Sym2 V) :
    e ∈ edgesOn G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  simp [edgesOn, mem_sym2_iff]

lemma card_edgesOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (edgesOn G S).card = (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have h := map_edgeFinset_induce (G := G) (s := (S : Set V))
  have hc := congrArg Finset.card h
  convert! hc.symm using 1 <;> simp [edgesOn]
  congr 2
  exact Subsingleton.elim _ _

lemma touching_le_sum_edgesOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {p : ℕ} (f : V → Fin p) :
    (BalancedUnion.touching G.edgeFinset B).card ≤
      ∑ i : Fin p, (edgesOn G (B ∪ univ.filter (fun v => f v = i))).card := by
  classical
  apply le_trans (card_le_card (t := univ.biUnion
    (fun i : Fin p => edgesOn G (B ∪ univ.filter (fun v => f v = i)))) ?_)
    card_biUnion_le
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨he, w, hwB, hw⟩ := BalancedUnion.mem_touching.mp he
    rcases (Sym2.mem_iff.mp hw) with hwu | hwv
    · subst w
      apply mem_biUnion.mpr
      refine ⟨f v, mem_univ _, ?_⟩
      simp only [edgesOn, mem_inter, mk_mem_sym2_iff]
      exact ⟨he, mem_union_left _ hwB, mem_union_right _ (by simp)⟩
    · subst w
      apply mem_biUnion.mpr
      refine ⟨f u, mem_univ _, ?_⟩
      simp only [edgesOn, mem_inter, mk_mem_sym2_iff]
      exact ⟨he, mem_union_right _ (by simp), mem_union_left _ hwB⟩

lemma touching_add_compl_edges (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    (BalancedUnion.touching G.edgeFinset B).card + (edgesOn G Bᶜ).card = G.edgeFinset.card := by
  classical
  have heq : BalancedUnion.touching G.edgeFinset B = G.edgeFinset \ edgesOn G Bᶜ := by
    ext e
    simp only [BalancedUnion.mem_touching, mem_sdiff, mem_edgesOn, mem_compl]
    constructor
    · rintro ⟨he, v, hvB, hve⟩
      exact ⟨he, fun h => h.2 v hve hvB⟩
    · rintro ⟨he, hno⟩
      refine ⟨he, ?_⟩
      by_contra hh
      push_neg at hh
      exact hno ⟨he, fun v hve hvB => hh v hvB hve⟩
  rw [heq]
  apply card_sdiff_add_card_eq_card
  exact inter_subset_left

lemma top_set_degree_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : ∀ x ∈ B, ∀ y ∉ B, G.degree y ≤ G.degree x)
    (y : V) (hy : y ∉ B) :
    B.card * G.degree y ≤ 2 * G.edgeFinset.card := by
  classical
  calc
    B.card * G.degree y = ∑ _x ∈ B, G.degree y := by simp
    _ ≤ ∑ x ∈ B, G.degree x := sum_le_sum (fun x hx => hB x hx y hy)
    _ ≤ ∑ x : V, G.degree x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

lemma small_set_incidence_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (p : ℕ) (hp : 0 < p)
    (hpn : p ≤ Fintype.card V)
    (hpower : (p : ℝ) * (4 / (p : ℝ)) ^ r ≤ 1 / 4)
    (hmax : ∀ S : Finset V, ((edgesOn G S).card : ℝ) ≤ C * (S.card : ℝ) ^ r)
    (B : Finset V) (hB : B.card ≤ Fintype.card V / p + 1) :
    ((BalancedUnion.touching G.edgeFinset B).card : ℝ) ≤
      C * (Fintype.card V : ℝ) ^ r / 4 := by
  classical
  let n := Fintype.card V
  let k := n / p + 1
  have hnk : n ≤ p * k := (Nat.lt_mul_div_succ n hp).le
  obtain ⟨f, hf⟩ := exists_small_fibers (V := V) p k hnk
  have hpk : p * k ≤ 2 * n := by
    dsimp [k]
    have hdiv := Nat.mul_div_le n p
    change p ≤ n at hpn
    nlinarith
  have hpart (i : Fin p) :
      ((edgesOn G (B ∪ univ.filter (fun v => f v = i))).card : ℝ) ≤
        C * ((4 / (p : ℝ)) * n) ^ r := by
    let S := B ∪ univ.filter (fun v => f v = i)
    have hsize : p * S.card ≤ 4 * n := by
      have hc := card_union_le B (univ.filter (fun v => f v = i))
      have hf' := hf i
      change B.card ≤ k at hB
      have hs : S.card ≤ 2 * k := by dsimp [S]; omega
      nlinarith [Nat.mul_le_mul_left p hs]
    have hsize' : (S.card : ℝ) ≤ (4 / (p : ℝ)) * n := by
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hh : (p : ℝ) * S.card ≤ 4 * n := by exact_mod_cast hsize
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hp').mpr
      nlinarith
    exact (hmax S).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hsize' hr) hC)
  have htouch : ((BalancedUnion.touching G.edgeFinset B).card : ℝ) ≤
      ∑ i : Fin p, ((edgesOn G (B ∪ univ.filter (fun v => f v = i))).card : ℝ) := by
    exact_mod_cast touching_le_sum_edgesOn G B f
  calc
    ((BalancedUnion.touching G.edgeFinset B).card : ℝ) ≤
        ∑ i : Fin p, ((edgesOn G (B ∪ univ.filter (fun v => f v = i))).card : ℝ) := htouch
    _ ≤ ∑ _i : Fin p, C * ((4 / (p : ℝ)) * n) ^ r := sum_le_sum (fun i _ => hpart i)
    _ = ((p : ℝ) * (4 / (p : ℝ)) ^ r) * (C * (n : ℝ) ^ r) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ (1 / 4) * (C * (n : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_right hpower (by positivity)
    _ = C * (Fintype.card V : ℝ) ^ r / 4 := by dsimp [n]; ring

noncomputable def induceMapIso (G : SimpleGraph V) (S : Finset V) (T : Finset (S : Set V)) :
    (G.induce (S : Set V)).induce (T : Set (S : Set V)) ≃g
      G.induce ((T.map (.subtype (fun v => v ∈ (S : Set V))) : Finset V) : Set V) :=
  { Finset.equivMap (.subtype (fun v => v ∈ (S : Set V))) T with
    map_rel_iff' := Iff.rfl }

lemma card_edgesOn_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : Finset (S : Set V)) :
    (edgesOn (G.induce (S : Set V)) T).card =
      (edgesOn G (T.map (.subtype (fun v => v ∈ (S : Set V))))).card := by
  classical
  rw [card_edgesOn, card_edgesOn]
  exact (induceMapIso G S T).card_edgeFinset_eq

lemma exists_density_maximizer (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (hr : 0 < r) (hG : 0 < G.edgeFinset.card) :
    ∃ S : Finset V, ∃ C : ℝ, S.Nonempty ∧ 0 < C ∧
      (∀ T : Finset V, ((edgesOn G T).card : ℝ) ≤ C * (T.card : ℝ) ^ r) ∧
      C * (S.card : ℝ) ^ r = (edgesOn G S).card := by
  classical
  let score : Finset V → ℝ := fun S => ((edgesOn G S).card : ℝ) / (S.card : ℝ) ^ r
  obtain ⟨S, _, hmax⟩ := exists_max_image (univ : Finset (Finset V)) score (by simp)
  have hscore : ∀ T : Finset V, score T ≤ score S := fun T => hmax T (mem_univ _)
  have hn : 0 < Fintype.card V := by
    have hbound := G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow (Fintype.card V) 2)
    nlinarith
  have huniv : 0 < score univ := by
    dsimp [score]
    simp only [edgesOn, Finset.sym2_univ, inter_univ, card_univ]
    apply div_pos (by exact_mod_cast hG)
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) r
  have hC : 0 < score S := huniv.trans_le (hscore univ)
  have hS : S.Nonempty := by
    by_contra h
    have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [score, hempty, edgesOn, sym2_empty, inter_empty, card_empty,
      Nat.cast_zero, zero_div] at hC
    exact lt_irrefl 0 hC
  refine ⟨S, score S, hS, hC, ?_, ?_⟩
  · intro T
    by_cases hT : T = ∅
    · subst T
      simp [edgesOn, Real.zero_rpow hr.ne']
    · have hTpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hTpos r)).mp (hscore T)
  · dsimp [score]
    apply div_mul_cancel₀
    exact (Real.rpow_pos_of_pos (by exact_mod_cast card_pos.mpr hS) r).ne'

lemma exists_regular_copy_of_maximal_density (G : SimpleGraph V) [DecidableRel G.Adj]
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (p : ℕ) (hp : 2 ≤ p)
    (hpn : p ≤ Fintype.card V)
    (hpower : (p : ℝ) * (4 / (p : ℝ)) ^ r ≤ 1 / 4)
    (hmax : ∀ S : Finset V, ((edgesOn G S).card : ℝ) ≤ C * (S.card : ℝ) ^ r)
    (hedge : C * (Fintype.card V : ℝ) ^ r = G.edgeFinset.card)
    (hdense : 8 * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), ∃ _ : DecidableRel H.Adj,
      H ⊑ G ∧ G.edgeFinset.card ≤ 2 * H.edgeFinset.card ∧
      ∃ d : ℕ, 0 < d ∧ ∀ v, d ≤ H.degree v ∧ H.degree v ≤ 32 * p * d := by
  classical
  let n := Fintype.card V
  let e := G.edgeFinset.card
  let k := n / p + 1
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < p) hpn
  have hk : k ≤ n := Nat.div_lt_self hn (by omega)
  obtain ⟨B, hBk, hBtop⟩ := exists_top_set (G.degree ·) k hk
  have htouch := small_set_incidence_bound G r C hr hC p (by omega) hpn hpower hmax B hBk.le
  rw [hedge] at htouch
  have htouch' : 4 * (BalancedUnion.touching G.edgeFinset B).card ≤ e := by
    have h : (4 : ℝ) * (BalancedUnion.touching G.edgeFinset B).card ≤ G.edgeFinset.card := by
      linarith
    exact_mod_cast h
  let W := ((Bᶜ : Finset V) : Set V)
  let G₀ : SimpleGraph W := G.induce ((Bᶜ : Finset V) : Set V)
  let d := e / (8 * n)
  have h8n : 0 < 8 * n := by omega
  have hd : 0 < d := Nat.div_pos hdense h8n
  obtain ⟨S, hSdegree, hSloss⟩ := exists_dense_core G₀ d
  let G₁ := G₀.induce (S : Set W)
  let fcopy : Copy G₁ G := (Copy.induce G ((Bᶜ : Finset V) : Set V)).comp (Copy.induce G₀ (S : Set W))
  have hW : Fintype.card W ≤ n := by
    rw [show Fintype.card W = (Bᶜ : Finset V).card from Fintype.card_coe (Bᶜ : Finset V)]
    exact card_le_univ _
  have hcut : (BalancedUnion.touching G.edgeFinset B).card + G₀.edgeFinset.card = e := by
    simpa only [card_edgesOn] using touching_add_compl_edges G B
  have hcore : G₀.edgeFinset.card ≤ G₁.edgeFinset.card + d * n :=
    hSloss.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left d ((Nat.sub_le _ _).trans hW)) _)
  have hdn : 8 * (d * n) ≤ e := by
    have h := Nat.div_mul_le_self e (8 * n)
    dsimp [d]
    nlinarith
  have hedge₁ : e ≤ 2 * G₁.edgeFinset.card := by nlinarith
  have hedn : e ≤ 16 * n * d := by
    have h := Nat.lt_mul_div_succ e h8n
    change e < 8 * n * (d + 1) at h
    nlinarith
  have hdegree₁ (v : (S : Set W)) :
      d ≤ G₁.degree v ∧ G₁.degree v ≤ 32 * p * d := by
    refine ⟨hSdegree v, ?_⟩
    apply (fcopy.degree_le v).trans
    change G.degree v.1.1 ≤ 32 * p * d
    have hy : v.1.1 ∉ B := mem_compl.mp v.1.2
    have htop := top_set_degree_bound G B hBtop v.1.1 hy
    rw [hBk] at htop
    have hnk : n ≤ p * k := (Nat.lt_mul_div_succ n (by omega)).le
    have hfirst : n * G.degree v.1.1 ≤ 2 * p * e := by
      have h₁ := Nat.mul_le_mul_right (G.degree v.1.1) hnk
      have h₂ := Nat.mul_le_mul_left p htop
      nlinarith
    have hsecond := Nat.mul_le_mul_left (2 * p) hedn
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    nlinarith
  let φ := Fintype.equivFin (S : Set W)
  let H := G₁.map φ
  let iso : G₁ ≃g H := Iso.map φ G₁
  refine ⟨Fintype.card (S : Set W), H, inferInstance, ⟨fcopy.comp iso.symm.toCopy⟩, ?_,
    d, hd, ?_⟩
  · rwa [← iso.card_edgeFinset_eq]
  · intro v
    have hi : H.degree v = G₁.degree (φ.symm v) := by
      have h := iso.degree_eq (φ.symm v)
      change H.degree (φ (φ.symm v)) = G₁.degree (φ.symm v) at h
      rwa [Equiv.apply_symm_apply] at h
    rw [hi]
    exact hdegree₁ (φ.symm v)

/-- A graph with sufficiently large power-density contains an almost-regular copy
retaining at least half its power-density. -/
lemma exists_regular_copy (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (hr : 1 < r) (p : ℕ) (hp : 2 ≤ p)
    (hpower : (p : ℝ) * (4 / (p : ℝ)) ^ r ≤ 1 / 4)
    (hlarge : ((p : ℝ) ^ 2 + 8) * (Fintype.card V : ℝ) ^ r < G.edgeFinset.card) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), ∃ _ : DecidableRel H.Adj,
      H ⊑ G ∧ 0 < m ∧
      (G.edgeFinset.card : ℝ) * (m : ℝ) ^ r ≤
        2 * (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r ∧
      ∃ d : ℕ, 0 < d ∧ ∀ v, d ≤ H.degree v ∧ H.degree v ≤ 32 * p * d := by
  classical
  have hr0 : 0 < r := by linarith
  have hG : 0 < G.edgeFinset.card := by
    have h0 : (0 : ℝ) ≤ ((p : ℝ) ^ 2 + 8) * (Fintype.card V : ℝ) ^ r := by positivity
    exact_mod_cast h0.trans_lt hlarge
  obtain ⟨S, C, hS, hC, hmax, hSedge⟩ := exists_density_maximizer G r hr0 hG
  have hwhole : (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ r := by
    simpa [edgesOn] using hmax univ
  have hn : 0 < Fintype.card V := by
    have hbound := G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow (Fintype.card V) 2)
    nlinarith
  have hCbig : (p : ℝ) ^ 2 + 8 < C := by
    have hnPow : (0 : ℝ) < (Fintype.card V : ℝ) ^ r :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn) r
    nlinarith
  let W := (S : Set V)
  let G₀ : SimpleGraph W := G.induce (S : Set V)
  have hcard : Fintype.card W = S.card := Fintype.card_coe S
  have hSpos : 0 < S.card := card_pos.mpr hS
  have hSm : (S.card : ℝ) ≤ (S.card : ℝ) ^ r :=
    Analytic.natCast_le_rpow r hr.le _ hSpos
  have hSpow : 1 ≤ (S.card : ℝ) ^ r := by
    have hh : (1 : ℝ) ≤ S.card := by exact_mod_cast hSpos
    exact hh.trans hSm
  have he₀ : C * (Fintype.card W : ℝ) ^ r = G₀.edgeFinset.card := by
    rw [hcard]
    simpa only [card_edgesOn] using hSedge
  have he₀bound : (G₀.edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h := G₀.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow (Fintype.card W) 2)
    rw [hcard] at h
    exact_mod_cast h
  have hCbound : C ≤ (S.card : ℝ) ^ 2 := by
    calc
      C ≤ C * (S.card : ℝ) ^ r := by nlinarith
      _ = G₀.edgeFinset.card := by simpa only [hcard] using he₀
      _ ≤ (S.card : ℝ) ^ 2 := he₀bound
  have hpS : p ≤ Fintype.card W := by
    rw [hcard]
    by_contra h
    have hh : (S.card : ℝ) ≤ p := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    nlinarith
  have hdense : 8 * Fintype.card W ≤ G₀.edgeFinset.card := by
    have h8 : (8 : ℝ) ≤ C := by nlinarith
    have h : (8 : ℝ) * S.card ≤ G₀.edgeFinset.card := by
      calc
        8 * (S.card : ℝ) ≤ 8 * (S.card : ℝ) ^ r := by nlinarith
        _ ≤ C * (S.card : ℝ) ^ r := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = G₀.edgeFinset.card := by simpa only [hcard] using he₀
    rw [hcard]
    exact_mod_cast h
  have hmax₀ : ∀ T : Finset W, ((edgesOn G₀ T).card : ℝ) ≤ C * (T.card : ℝ) ^ r := by
    intro T
    rw [card_edgesOn_induce]
    simpa only [card_map] using hmax (T.map (.subtype (fun v => v ∈ (S : Set V))))
  obtain ⟨m, H, hdec, hHG₀, hedge, d, hd, hdegrees⟩ :=
    exists_regular_copy_of_maximal_density G₀ r C hr0.le hC.le p hp hpS hpower hmax₀ he₀ hdense
  have hm : m ≤ Fintype.card W := by
    obtain ⟨f⟩ := hHG₀
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have he₀pos : 0 < G₀.edgeFinset.card := by
    have h : (0 : ℝ) < C * (Fintype.card W : ℝ) ^ r := by
      apply mul_pos hC
      apply Real.rpow_pos_of_pos
      rw [hcard]
      exact_mod_cast hSpos
    rw [he₀] at h
    exact_mod_cast h
  have hHpos : 0 < H.edgeFinset.card := by omega
  have hmpos : 0 < m := by
    have hbound := H.card_edgeFinset_le_card_choose_two
    simp only [Fintype.card_fin] at hbound
    have hbound' := hbound.trans (Nat.choose_le_pow m 2)
    nlinarith
  refine ⟨m, H, hdec, hHG₀.trans ⟨Copy.induce G (S : Set V)⟩, hmpos, ?_, d, hd, hdegrees⟩
  have hmR : (m : ℝ) ^ r ≤ (Fintype.card W : ℝ) ^ r :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hr0.le
  calc
    (G.edgeFinset.card : ℝ) * (m : ℝ) ^ r ≤
        (C * (Fintype.card V : ℝ) ^ r) * (m : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right hwhole (by positivity)
    _ ≤ (C * (Fintype.card V : ℝ) ^ r) * (Fintype.card W : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hmR (by positivity)
    _ = (G₀.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r := by
      rw [← he₀]
      ring
    _ ≤ 2 * (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ r := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hedge) (by positivity)

end Regularization
end Erdos571
