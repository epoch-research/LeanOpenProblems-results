import FormalConjecturesUtil

/-!
# Graph Distance to Vertex Sets and Ball Bipartiteness

Defines the `ℕ∞`-valued distance `distToSet G X w` from a vertex `w` to a vertex subset `X`,
proves its Lipschitz and edge-deletion monotonicity properties, and proves the Ball Bipartiteness
Lemma: if every closed odd walk in `G` has length `> (|X| + 1)(2R + 1)`, then the radius-`R` ball
around `X` in `G` is bipartite (`Colorable 2`).
-/

namespace Erdos74Proof

open SimpleGraph

section DistToSet

variable {W : Type*}

/-- Shortest walk distance in `ℕ∞` (`⊤` when unreachable) from `w` to a vertex set `X` in `G`. -/
noncomputable def distToSet (G : SimpleGraph W) (X : Set W) (w : W) : ℕ∞ :=
  ⨅ (x : W) (_ : x ∈ X) (p : G.Walk w x), (p.length : ℕ∞)

lemma distToSet_le_of_walk {G : SimpleGraph W} {X : Set W} {w x : W}
    (hx : x ∈ X) (p : G.Walk w x) :
    distToSet G X w ≤ (p.length : ℕ∞) := by
  unfold distToSet
  exact iInf_le_of_le x (iInf_le_of_le hx (iInf_le _ p))

lemma distToSet_eq_zero_of_mem {G : SimpleGraph W} {X : Set W} {w : W} (hw : w ∈ X) :
    distToSet G X w = 0 :=
  le_antisymm (by simpa using distToSet_le_of_walk hw Walk.nil) zero_le

lemma distToSet_le_coe_iff {G : SimpleGraph W} {X : Set W} {w : W} {R : ℕ} :
    distToSet G X w ≤ (R : ℕ∞) ↔ ∃ x ∈ X, ∃ p : G.Walk w x, p.length ≤ R := by
  constructor
  · intro h
    have hlt : distToSet G X w < ((R + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (by norm_cast; omega)
    unfold distToSet at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨x, hx, p, hp⟩ := hlt
    refine ⟨x, hx, p, ?_⟩
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hp)
  · rintro ⟨x, hx, p, hp⟩
    exact (distToSet_le_of_walk hx p).trans (by exact_mod_cast hp)

lemma distToSet_eq_zero_iff {G : SimpleGraph W} {X : Set W} {w : W} :
    distToSet G X w = 0 ↔ w ∈ X := by
  constructor
  · intro h
    have hle : distToSet G X w ≤ ((0 : ℕ) : ℕ∞) := by simp [h]
    rw [distToSet_le_coe_iff] at hle
    obtain ⟨x, hx, p, hp⟩ := hle
    have hnil : p.Nil := Walk.length_eq_zero_iff.mp (by omega)
    have hwx : w = x := hnil.eq
    rwa [hwx]
  · exact distToSet_eq_zero_of_mem

lemma distToSet_le_add_one_of_adj {G : SimpleGraph W} {X : Set W} {u v : W}
    (hadj : G.Adj u v) :
    distToSet G X u ≤ distToSet G X v + 1 := by
  unfold distToSet
  have h1 : (⨅ (x : W) (_ : x ∈ X) (p : G.Walk u x), (p.length : ℕ∞)) ≤
      ⨅ (x : W) (_ : x ∈ X) (q : G.Walk v x), ((q.length : ℕ∞) + 1) := by
    refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun q ↦ ?_
    have := distToSet_le_of_walk (G := G) hx (Walk.cons hadj q)
    simpa [distToSet] using this
  refine h1.trans ?_
  by_cases htop : (⨅ (x : W) (_ : x ∈ X) (q : G.Walk v x), (q.length : ℕ∞)) = ⊤
  · rw [htop]
    exact le_top
  · lift (⨅ (x : W) (_ : x ∈ X) (q : G.Walk v x), (q.length : ℕ∞)) to ℕ using htop with d hd
    have hd_le : distToSet G X v ≤ (d : ℕ∞) := by simp [distToSet, ← hd]
    rw [distToSet_le_coe_iff] at hd_le
    obtain ⟨x, hx, q, hq⟩ := hd_le
    refine iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le q ?_))
    exact_mod_cast Nat.add_le_add_right hq 1

/-- Even if edges `T` are deleted, if both endpoints of every edge in `T` lie in `X`, then
`distToSet (H.deleteEdges T) X` is still 1-Lipschitz with respect to every edge of `H`. -/
lemma distToSet_deleteEdges_le_add_one_of_adj {H : SimpleGraph W} {T : Set (Sym2 W)} {X : Set W}
    (hTX : ∀ e ∈ T, ∀ z ∈ e, z ∈ X) {u v : W} (hadj : H.Adj u v) :
    distToSet (H.deleteEdges T) X u ≤ distToSet (H.deleteEdges T) X v + 1 := by
  by_cases he : s(u, v) ∈ T
  · have hu : u ∈ X := hTX s(u, v) he u (by simp)
    rw [distToSet_eq_zero_of_mem hu]
    exact zero_le
  · apply distToSet_le_add_one_of_adj
    rw [deleteEdges_adj]
    exact ⟨hadj, he⟩

private lemma distToSet_le_walk_length_mono {H : SimpleGraph W} {T₁ T₂ : Set (Sym2 W)}
    {X₁ X₂ : Set W} (hX : X₁ ⊆ X₂) (hT₂ : ∀ e ∈ T₂, ∀ z ∈ e, z ∈ X₂)
    {w x : W} (hx : x ∈ X₁) (p : (H.deleteEdges T₁).Walk w x) :
    distToSet (H.deleteEdges T₂) X₂ w ≤ (p.length : ℕ∞) := by
  induction p with
  | nil =>
    simp only [Walk.length_nil, CharP.cast_eq_zero]
    exact le_of_eq (distToSet_eq_zero_of_mem (hX hx))
  | @cons a b c hab q ih =>
    rw [deleteEdges_adj] at hab
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      distToSet (H.deleteEdges T₂) X₂ a
          ≤ distToSet (H.deleteEdges T₂) X₂ b + 1 :=
        distToSet_deleteEdges_le_add_one_of_adj hT₂ hab.1
      _ ≤ (q.length : ℕ∞) + 1 := add_le_add (ih hx) le_rfl

/-- Monotonicity of `distToSet` across shells when `X₁ ⊆ X₂` and `V(T₂) ⊆ X₂`. -/
lemma distToSet_deleteEdges_mono {H : SimpleGraph W} {T₁ T₂ : Set (Sym2 W)} {X₁ X₂ : Set W}
    (hX : X₁ ⊆ X₂) (hT₂ : ∀ e ∈ T₂, ∀ z ∈ e, z ∈ X₂) (w : W) :
    distToSet (H.deleteEdges T₂) X₂ w ≤ distToSet (H.deleteEdges T₁) X₁ w := by
  unfold distToSet
  refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun p ↦ ?_
  exact distToSet_le_walk_length_mono hX hT₂ hx p

end DistToSet

section WalkSlice

variable {W : Type*} {G : SimpleGraph W}

/-- Prefix of `n` steps of a walk `p`. -/
def walkTake {u v : W} : (p : G.Walk u v) → (n : ℕ) → G.Walk u (p.getVert n)
  | .nil, _ => .nil
  | .cons _ _, 0 => .nil
  | .cons h q, n + 1 => .cons h (walkTake q n)

/-- Suffix after `n` steps of a walk `p`. -/
def walkDrop {u v : W} : (p : G.Walk u v) → (n : ℕ) → G.Walk (p.getVert n) v
  | .nil, _ => .nil
  | .cons h q, 0 => .cons h q
  | .cons _ q, n + 1 => walkDrop q n

lemma walkTake_length {u v : W} :
    ∀ (p : G.Walk u v) (n : ℕ), n ≤ p.length → (walkTake p n).length = n
  | .nil, 0, _ => rfl
  | .nil, n + 1, hn => by simp at hn
  | .cons _ _, 0, _ => rfl
  | .cons h q, n + 1, hn => by
    have hq : n ≤ q.length := by
      simp only [Walk.length_cons] at hn
      omega
    change (walkTake q n).length + 1 = n + 1
    rw [walkTake_length q n hq]

lemma walkDrop_length {u v : W} :
    ∀ (p : G.Walk u v) (n : ℕ), (walkDrop p n).length = p.length - n
  | .nil, _ => by simp [walkDrop]
  | .cons _ q, 0 => by
    change q.length + 1 = (q.length + 1) - 0
    omega
  | .cons _ q, n + 1 => by
    change (walkDrop q n).length = (q.length + 1) - (n + 1)
    rw [walkDrop_length q n]
    omega

lemma walkDrop_getVert {u v : W} :
    ∀ (p : G.Walk u v) (a k : ℕ), (walkDrop p a).getVert k = p.getVert (a + k)
  | .nil, _, _ => by simp [walkDrop]
  | .cons _ _, 0, _ => by
    simp only [walkDrop, Nat.zero_add]
    rfl
  | .cons _ q, a + 1, k => by
    simp only [walkDrop, Nat.succ_add, Walk.getVert_cons_succ]
    exact walkDrop_getVert q a k

/-- Subwalk of `p` from step `a` to step `b` (`a ≤ b ≤ p.length`). -/
def walkSub {u v : W} (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) :
    G.Walk (p.getVert a) (p.getVert b) :=
  (walkTake (walkDrop p a) (b - a)).copy rfl
    (by rw [walkDrop_getVert, Nat.add_sub_of_le hab])

lemma walkSub_length {u v : W} (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSub p a b hab).length = b - a := by
  unfold walkSub
  rw [Walk.length_copy, walkTake_length]
  rw [walkDrop_length]
  omega

/-- Any walk in `G` from `w` to `x ∈ X` of length `≤ R` stays inside the ball
`{z | distToSet G X z ≤ R}` and therefore lifts to `G.induce B`. -/
def liftWalkToBall {X : Set W} {R : ℕ} {x : W} (hx : x ∈ X) :
    ∀ {w : W} (p : G.Walk w x) (hp : p.length ≤ R),
      (G.induce {z : W | distToSet G X z ≤ (R : ℕ∞)}).Walk
        ⟨w, distToSet_le_coe_iff.mpr ⟨x, hx, p, hp⟩⟩
        ⟨x, by simp [distToSet_eq_zero_of_mem hx]⟩
  | _, .nil, _ => .nil
  | _, .cons hab q, hp =>
    have hq : q.length ≤ R := by
      simp only [Walk.length_cons] at hp
      omega
    have hadj : (G.induce {z : W | distToSet G X z ≤ (R : ℕ∞)}).Adj
        ⟨_, distToSet_le_coe_iff.mpr ⟨x, hx, .cons hab q, hp⟩⟩
        ⟨_, distToSet_le_coe_iff.mpr ⟨x, hx, q, hq⟩⟩ := hab
    .cons hadj (liftWalkToBall hx q hq)

lemma liftWalkToBall_length {X : Set W} {R : ℕ} {x : W} (hx : x ∈ X) :
    ∀ {w : W} (p : G.Walk w x) (hp : p.length ≤ R),
      (liftWalkToBall hx p hp).length = p.length
  | _, .nil, _ => rfl
  | _, .cons hab q, hp => by
    have hq : q.length ≤ R := by
      simp only [Walk.length_cons] at hp
      omega
    change (liftWalkToBall hx q hq).length + 1 = q.length + 1
    rw [liftWalkToBall_length hx q hq]

end WalkSlice

section BallBipartiteness

/-- **Ball Bipartiteness Lemma**: If every closed odd walk in `G` has length strictly greater than
`(X.card + 1) * (2 * R + 1)`, then the induced subgraph of `G` on the radius-`R` ball around `X`
is bipartite (`Colorable 2`). -/
theorem ball_bipartite {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (X : Finset W) (R : ℕ)
    (hodd : ∀ (u : W) (w : G.Walk u u), Odd w.length → (X.card + 1) * (2 * R + 1) < w.length) :
    (G.induce {z : W | distToSet G (X : Set W) z ≤ (R : ℕ∞)}).Colorable 2 := by
  let B : Set W := {z : W | distToSet G (X : Set W) z ≤ (R : ℕ∞)}
  let GB := G.induce B
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  by_contra hnot
  have hex : ∃ n : ℕ, ∃ (u : B) (w : GB.Walk u u), Odd w.length ∧ w.length = n := by
    simp only [not_forall] at hnot
    obtain ⟨u, w, hw⟩ := hnot
    exact ⟨w.length, u, w, Nat.not_even_iff_odd.mp hw, rfl⟩
  classical
  let Lmin : ℕ := Nat.find hex
  have hLmin_spec : ∃ (u : B) (w : GB.Walk u u), Odd w.length ∧ w.length = Lmin :=
    Nat.find_spec hex
  obtain ⟨u, w, hwOdd, hwLen⟩ := hLmin_spec
  have hLmin_gt : (X.card + 1) * (2 * R + 1) < Lmin := by
    let wG := w.map (Embedding.induce B).toHom
    have hwG_len : wG.length = Lmin := (w.length_map (Embedding.induce B).toHom).trans hwLen
    have hwG_odd : Odd wG.length := by
      rw [hwG_len, ← hwLen]
      exact hwOdd
    have := hodd _ wG hwG_odd
    omega
  -- Sample X.card + 1 vertices along w at spacing (2 * R + 1)
  let step : ℕ := 2 * R + 1
  let vSample : Fin (X.card + 1) → B := fun t ↦ w.getVert (t.val * step)
  have hv_near : ∀ t : Fin (X.card + 1),
      ∃ (x : X) (γ : GB.Walk (vSample t) ⟨x.1, by simp [B, distToSet_eq_zero_of_mem x.2]⟩),
        γ.length ≤ R := by
    intro t
    have hmem : distToSet G (X : Set W) (vSample t).1 ≤ (R : ℕ∞) := (vSample t).2
    rw [distToSet_le_coe_iff] at hmem
    obtain ⟨x, hxX, p, hp⟩ := hmem
    refine ⟨⟨x, hxX⟩, liftWalkToBall hxX p hp, ?_⟩
    rw [liftWalkToBall_length]
    exact hp
  let xChoice : Fin (X.card + 1) → X := fun t ↦ (hv_near t).choose
  have hcard_lt : Fintype.card X < Fintype.card (Fin (X.card + 1)) := by
    simp
  obtain ⟨t₁, t₂, ht_ne, hxeq⟩ := Fintype.exists_ne_map_eq_of_card_lt xChoice hcard_lt
  wlog ht_lt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ ht_ne.symm hxeq.symm (lt_of_le_of_ne (le_of_not_gt ht_lt) ht_ne.symm)
  let a : ℕ := t₁.val * step
  let b : ℕ := t₂.val * step
  have hab : a ≤ b := Nat.mul_le_mul_right step (le_of_lt ht_lt)
  have hba_ge : step ≤ b - a := by
    have hdiff : b - a = (t₂.val - t₁.val) * step := by
      dsimp [a, b]
      rw [Nat.sub_mul]
    have h1 : 1 ≤ t₂.val - t₁.val := by
      have : t₁.val < t₂.val := ht_lt
      omega
    calc
      step = 1 * step := by simp
      _ ≤ (t₂.val - t₁.val) * step := Nat.mul_le_mul_right step h1
      _ = b - a := hdiff.symm
  have hb_bound : b ≤ X.card * step := by
    have ht₂ : t₂.val ≤ X.card := Nat.lt_succ_iff.mp t₂.isLt
    exact Nat.mul_le_mul_right step ht₂
  have hstep_sum : (X.card + 1) * step = X.card * step + step := by ring
  have hLmin_gt' : X.card * step + step < Lmin := by
    dsimp [step] at hstep_sum ⊢
    omega
  have hb_le : b ≤ w.length := by omega
  have hrem_ge : step < Lmin - (b - a) := by omega
  -- Split w into P₁ (from vSample t₁ to vSample t₂) and P₂ (from vSample t₂ to vSample t₁)
  let P₁ : GB.Walk (vSample t₁) (vSample t₂) := walkSub w a b hab
  have hP₁_len : P₁.length = b - a := walkSub_length w a b hab hb_le
  let P₂ : GB.Walk (vSample t₂) (vSample t₁) := (walkDrop w b).append (walkTake w a)
  have hP₂_len : P₂.length = Lmin - (b - a) := by
    have ha_le : a ≤ w.length := hab.trans hb_le
    simp only [P₂, Walk.length_append, walkDrop_length, walkTake_length w a ha_le]
    omega
  -- Construct short shortcut walk Q in GB of length ≤ 2 * R between vSample t₁ and vSample t₂
  let γ₁ := (hv_near t₁).choose_spec.choose
  have hγ₁ : γ₁.length ≤ R := (hv_near t₁).choose_spec.choose_spec
  let γ₂ := (hv_near t₂).choose_spec.choose
  have hγ₂ : γ₂.length ≤ R := (hv_near t₂).choose_spec.choose_spec
  have hend_eq : (⟨(xChoice t₁).1, by simp [B, distToSet_eq_zero_of_mem (xChoice t₁).2]⟩ : B) =
      ⟨(xChoice t₂).1, by simp [B, distToSet_eq_zero_of_mem (xChoice t₂).2]⟩ := by
    simp only [hxeq]
  let Q : GB.Walk (vSample t₁) (vSample t₂) :=
    γ₁.append ((γ₂.copy rfl hend_eq.symm).reverse)
  have hQ_len : Q.length ≤ 2 * R := by
    simp only [Q, Walk.length_append, Walk.length_reverse, Walk.length_copy]
    omega
  -- Form closed walks W₁ and W₂ of lengths summing to Lmin + 2 * Q.length (odd)
  let W₁ : GB.Walk (vSample t₁) (vSample t₁) := P₁.append Q.reverse
  let W₂ : GB.Walk (vSample t₁) (vSample t₁) := Q.append P₂
  have hQ_lt_step : Q.length < step := by
    dsimp [step]
    omega
  have hW₁_lt : W₁.length < Lmin := by
    have hW₁_eq : W₁.length = P₁.length + Q.length := by
      simp [W₁, Walk.length_append, Walk.length_reverse]
    omega
  have hW₂_lt : W₂.length < Lmin := by
    have hW₂_eq : W₂.length = Q.length + P₂.length := by
      simp [W₂, Walk.length_append]
    omega
  have hsum_odd : Odd (W₁.length + W₂.length) := by
    have hW₁_eq : W₁.length = P₁.length + Q.length := by
      simp [W₁, Walk.length_append, Walk.length_reverse]
    have hW₂_eq : W₂.length = Q.length + P₂.length := by
      simp [W₂, Walk.length_append]
    have hsum_eq : W₁.length + W₂.length = w.length + 2 * Q.length := by
      omega
    rw [hsum_eq]
    obtain ⟨m, hm⟩ := hwOdd
    exact ⟨m + Q.length, by omega⟩
  -- At least one of W₁, W₂ has odd length < Lmin, contradicting Nat.find_min
  by_cases hW₁_odd : Odd W₁.length
  · exact Nat.find_min hex hW₁_lt ⟨vSample t₁, W₁, hW₁_odd, rfl⟩
  · have hW₂_odd : Odd W₂.length := by
      rw [Nat.not_odd_iff_even] at hW₁_odd
      obtain ⟨k₁, hk₁⟩ := hW₁_odd
      obtain ⟨k₂, hk₂⟩ := hsum_odd
      exact ⟨k₂ - k₁, by omega⟩
    exact Nat.find_min hex hW₂_lt ⟨vSample t₁, W₂, hW₂_odd, rfl⟩

end BallBipartiteness

end Erdos74Proof
