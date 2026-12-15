import Submission.Sampling

/-!
# Bounding shattering by sampling rows of a binary table

Suppose that a graph omits the pattern formed by adding one vertex with
prescribed adjacencies to `P`. If every `t`-vertex sample contains `P`,
then no set of more than `O_P(log t)` vertices is shattered by neighborhoods.
-/

namespace Erdos61

open SimpleGraph Finset Function

variable {I V : Type*}

/-- An induced copy with an extra vertex with trace `c` on it. -/
def WithTrace (P : SimpleGraph I) (G : SimpleGraph V) (c : I → Bool) : Prop :=
  ∃ e : I ↪ V, P = G.comap e ∧
    ∃ v : V, (∀ i, e i ≠ v) ∧ ∀ i, G.Adj (e i) v ↔ c i = true

/-- Every binary trace on the given column set is realized by a row. -/
def AllTraces {J : Type*} (G : SimpleGraph V) (u : J ↪ V) : Prop :=
  ∀ a : J → Bool, ∃ x : V, ∀ j, G.Adj x (u j) ↔ a j = true

private lemma power_succ_lower (x n : ℕ) :
    x ^ (n + 1) + (n + 1) * x ^ n ≤ (x + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+1) (n+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right (x+1) ih)
    rw [pow_succ x (n+1), pow_succ x n]
    linarith only [Nat.zero_le ((n+1)*x^n)]

private lemma miss_power (b d : ℕ) (hb : 0 < b) :
    2 ^ d * (b - 1) ^ (b * d) ≤ b ^ (b * d) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_sub_one, pow_mul x, ← mul_pow, pow_mul]
  apply Nat.pow_le_pow_left
  refine le_trans ?_ (power_succ_lower x x)
  rw [pow_succ x x]
  linarith only [Nat.zero_le (x^x)]

private lemma tally_miss {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X] (a : X) :
    tally (fun f : J → X => ∀ j, f j ≠ a) = (Fintype.card X - 1) ^ Fintype.card J := by
  classical
  let e : {f : J → X // ∀ j, f j ≠ a} ≃ (J → {x : X // x ≠ a}) :=
    ⟨fun f j => ⟨f.val j, f.property j⟩,fun f => ⟨fun j => (f j).val,fun j => (f j).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [tally_card, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have he : Fintype.card {x : X // x ≠ a} = Fintype.card X - 1 := by
    have ha : Fintype.card {x : X // x = a} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl (fun x : X => x = a), ha]
  rw [he]

/-- The probability of missing one specified pattern in a block of `2^|I| * d`
columns of a uniformly random Boolean table is at most `2⁻ᵈ`. -/
lemma tally_miss_columns [Fintype I] [DecidableEq I] {J : Type*} [Fintype J] [DecidableEq J]
    (c : I → Bool) (d : ℕ) (u : Fin (2 ^ Fintype.card I * d) ↪ J) :
    2 ^ d * tally (fun f : I → J → Bool => ∀ j, (fun i => f i (u j)) ≠ c) ≤
    Fintype.card (J → Bool) ^ Fintype.card I := by
  classical
  let b := 2 ^ Fintype.card I
  have hb : 0 < b := by unfold b; positivity
  let e : (I → J → Bool) ≃ (J → I → Bool) := ⟨flip, flip, fun _ => rfl, fun _ => rfl⟩
  let p := fun f : Fin (b*d) → I → Bool => ∀ j, f j ≠ c
  have ht : tally (fun f : I → J → Bool => ∀ j, (fun i => f i (u j)) ≠ c) =
      tally (fun f : J → I → Bool => p (f ∘ u)) := by
    rw [tally_sum,tally_sum]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [ht]
  have hr := tally_restrict u p
  have he : tally p = (b-1) ^ (b*d) := by
    simpa [p,b,Fintype.card_fun] using (tally_miss (J := Fin (b*d)) c)
  have hcb : Fintype.card (I → Bool) = b := by simp [b]
  rw [hcb,Fintype.card_fin,he] at hr
  have hpow : Fintype.card (J → Bool) ^ Fintype.card I = b ^ Fintype.card J := by
    simp [b, ← pow_mul, mul_comm]
  rw [hpow]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^(b*d) by positivity)
  rw [mul_left_comm _ (2^d), hr, mul_left_comm (2^d), mul_comm (b^(b*d))]
  exact Nat.mul_le_mul_left _ (miss_power b d hb)

variable {J : Type*} {G : SimpleGraph V} {u : J ↪ V}

lemma AllTraces.rows (hu : AllTraces G u) :
    ∃ r : (J → Bool) ↪ V, ∀ a j, G.Adj (r a) (u j) ↔ a j = true := by
  unfold AllTraces at hu
  choose r hr using hu
  refine ⟨⟨r,?_⟩,hr⟩
  intro a b hab
  funext j
  have he : a j = true ↔ b j = true := by rw [← hr,hab,hr]
  simpa using he

variable [Fintype I]

private lemma outside_columns (e : I ↪ V) (v : Fin (Fintype.card I + 1) ↪ V) :
    ∃ a, ∀ i, e i ≠ v a := by
  by_contra! hc
  choose f hf using hc
  have hi : Injective f := fun a b he => v.injective <|
    (hf a).symm.trans ((congrArg e he).trans (hf b))
  simpa using Fintype.card_le_of_injective f hi

private lemma sample_arith {n m t z : ℕ} (hn : 0 < n) (hz : z ≤ n) {a : ℕ}
    (h : n * n^m ≤ t^2 * n^m + t^m * (n * a))
    (ha : z * a ≤ (m+1) * n^m) : z ≤ t^2 + t^m * (m+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n * n^m by positivity)
  calc
    _ ≤ z * (t^2 * n^m + t^m * (n * a)) := Nat.mul_le_mul_left z h
    _ = z * (t^2 * n^m) + t^m * n * (z * a) := by ring
    _ ≤ n * (t^2 * n^m) + t^m * n * ((m+1) * n^m) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hz) (Nat.mul_le_mul_left _ ha)
    _ = _ := by ring

variable [DecidableEq I] [Fintype J]

/-- A shattered set and a ubiquitous induced subgraph force an extension of
that subgraph with any desired trace. -/
theorem extend_from_shattered {P : SimpleGraph I} (c : I → Bool) {t d : ℕ}
    (hc : ∀ f : Fin t ↪ V, ∃ g : I ↪ Fin t, P = G.comap (g.trans f))
    (hd : t ^ 2 + t ^ Fintype.card I * (Fintype.card I + 1) < 2 ^ d)
    (hs : (Fintype.card I + 1) * (2 ^ Fintype.card I * d) ≤ Fintype.card J)
    (hu : AllTraces G u) : WithTrace P G c := by
  classical
  let m := Fintype.card I
  let B := Fin (m+1)
  let C := Fin (2^m*d)
  obtain ⟨b⟩ : Nonempty (B × C ↪ J) := Embedding.nonempty_of_card_le (by
    simpa [B,C,m] using hs)
  let block : B → (C ↪ J) := fun a => ⟨fun j => b (a,j),fun _ _ h =>
    (Prod.mk.inj (b.injective h)).2⟩
  let n := Fintype.card (J → Bool)
  have hn : 0 < n := Fintype.card_pos
  have hz : 2^d ≤ n := by
    simp only [n, Fintype.card_fun, Fintype.card_bool]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^Fintype.card I))
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hs)
  obtain ⟨r,hr⟩ := hu.rows
  let p (f : I → J → Bool) := ∃ hi : Injective f,
    P = G.comap ((⟨f,hi⟩ : I ↪ (J → Bool)).trans r)
  have hp : n * n^m ≤ t^2 * n^m + t^m * (n * tally p) := by
    apply tally_of_samples hn t p
    intro f
    obtain ⟨g,hg⟩ := hc (f.trans r)
    exact ⟨g,f.injective.comp g.injective,hg⟩
  by_contra hno
  let q (f : I → J → Bool) (a : B) := ∀ j, (fun i => f i (block a j)) ≠ c
  have hbad : ∀ f, p f → ∃ a, q f a := by
    rintro f ⟨hi,hf⟩
    by_contra h
    have hg : ∀ a, ∃ j, (fun i => f i (block a j)) = c := by
      intro a
      by_contra! hj
      exact h ⟨a,hj⟩
    choose j hj using hg
    let v : B ↪ V := ⟨fun a => u (block a (j a)),fun _ _ e =>
      (Prod.mk.inj (b.injective (u.injective e))).1⟩
    let e := (⟨f,hi⟩ : I ↪ (J → Bool)).trans r
    obtain ⟨a,ha⟩ := outside_columns e v
    refine hno ⟨e,hf,v a,ha,?_⟩
    intro i
    change G.Adj (r (f i)) (u (block a (j a))) ↔ _
    rw [hr,show f i (block a (j a)) = c i from congrFun (hj a) i]
  have hm : 2^d * tally p ≤ (m+1)*n^m := by
    refine le_trans (Nat.mul_le_mul_left _ (tally_union q hbad)) ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _a : B, n^m := sum_le_sum fun a _ => tally_miss_columns c d (block a)
      _ = _ := by simp [B]
  exact hd.not_ge (sample_arith hn hz hp hm)

private lemma log_sample_estimate (l m e : ℕ) (hl : 0 < l) :
    let t := (2^l)^(e+1)
    t^2 + t^m*(m+1) < 2 ^ (l * ((e+1)*2 + ((e+1)*m+m) + 2)) := by
  intro t
  let k := 2^l
  have hk : 2 ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have hk' : 0 < k := by omega
  let a := (e+1)*2
  let b := (e+1)*m+m
  have ha : t^2 = k^a := (pow_mul k (e+1) 2).symm
  have hb : t^m * (m+1) ≤ k^b := by
    unfold b
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk _))
  rw [pow_mul 2 l, ha]
  calc
    _ ≤ k^(a+b) + k^(a+b) := Nat.add_le_add (Nat.pow_le_pow_right hk' (by omega))
      (hb.trans (Nat.pow_le_pow_right hk' (by omega)))
    _ = k^(a+b) * 2 := (mul_two _).symm
    _ < k^(a+b+2) := by
      rw [pow_add k (a+b) 2]; exact Nat.mul_lt_mul_of_pos_left (show 2 < k^2 by nlinarith) (pow_pos hk' _)

/-- The set family of all neighborhoods of single vertices. -/
noncomputable def neighborhoods [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact univ.image (fun x => G.neighborFinset x)

lemma traces_of_shatters [Fintype V] [DecidableEq V] {s : Finset V}
    (hs : (neighborhoods G).Shatters s) : AllTraces G (Embedding.subtype (· ∈ s)) := by
  classical
  intro a
  let b (x : V) := ∃ h : x ∈ s, a ⟨x,h⟩ = true
  obtain ⟨w,hw,he⟩ := hs (filter_subset b s)
  unfold neighborhoods at hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  refine ⟨x,?_⟩
  rintro ⟨v,hv⟩
  have h := congrArg (fun u : Finset V => v ∈ u) he
  simpa [hv,b] using Iff.of_eq h

/-- If `P` has a polynomial order bound, the neighborhood VC dimension of a graph
omitting a one-vertex extension of `P` grows at most logarithmically in `homSize`. -/
theorem vcDim_bound_of_no_trace {P : SimpleGraph I} (hP : FiniteBound P) :
    ∃ C : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (c : I → Bool), ¬ WithTrace P G c →
      (neighborhoods G).vcDim ≤ C * (Nat.log 2 (homSize G) + 1) := by
  obtain ⟨e,_,he⟩ := hP
  let m := Fintype.card I
  let b := (e+1)*2 + ((e+1)*m+m) + 2
  refine ⟨(m+1)*2^m*b,?_⟩
  intro V _ _ G c hno
  let l := Nat.log 2 (homSize G) + 1
  let t := (2^l)^(e+1)
  have hk : homSize G < 2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hk' : 2 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos _)
  have ht : 2 ≤ t := hk'.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hlt : homSize G ^ e < t := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hk.le _)
    exact Nat.pow_lt_pow_right hk' (Nat.lt_succ_self e)
  have hc (f : Fin t ↪ V) : ∃ g : I ↪ Fin t, P = G.comap (g.trans f) := by
    by_contra hn
    exact hlt.not_ge ((he t ht (G.comap f) (fun ⟨g,hg⟩ => hn ⟨g,hg⟩)).trans
      (Nat.pow_le_pow_left (homSize_pull_le G f) _))
  apply Finset.sup_le
  intro s hs
  have hu := traces_of_shatters (mem_shatterer.mp hs)
  by_contra! hsc
  apply hno
  apply extend_from_shattered c hc (log_sample_estimate l m e (Nat.succ_pos _)) _ hu
  rw [Fintype.card_coe]
  change (m+1)*(2^m*(l*b)) ≤ #s
  calc
    _ = (m+1)*2^m*b*l := by ring
    _ ≤ _ := hsc.le

omit [Fintype I] in
lemma WithTrace.embed (H : SimpleGraph I) (v : I) {c : {i // i ≠ v} → Bool}
    (hc : ∀ i : {i // i ≠ v}, H.Adj i.val v ↔ c i = true)
    (h : WithTrace (H.comap (Embedding.subtype (· ≠ v))) G c) :
    ∃ f : I ↪ V, H = G.comap f := by
  obtain ⟨g,hg,w,hw,ht⟩ := h
  let e := Equiv.optionSubtypeNe v
  let f : Option {i // i ≠ v} → V := fun a => a.elim w g
  have hi : Injective f := by
    rintro (_|x) (_|y) hxy
    · rfl
    · exact ((hw y) hxy.symm).elim
    · exact ((hw x) hxy).elim
    · exact congrArg some (g.injective hxy)
  let a := e.symm.toEmbedding.trans (⟨f,hi⟩ : Option {i // i ≠ v} ↪ V)
  have ha (x) : a (e x) = f x := congrArg f (e.symm_apply_apply x)
  refine ⟨a,?_⟩
  ext x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [comap_adj,ha,ha]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some j =>
      rw [adj_comm, G.adj_comm]
      exact (hc j).trans (ht j).symm
  | some i =>
    cases y with
    | none => exact (hc i).trans (ht i).symm
    | some j =>
      change (H.comap (Embedding.subtype (· ≠ v))).Adj i j ↔ (G.comap g).Adj i j
      rw [hg]

omit [Fintype I] in
/-- A uniform VC dimension bound whenever a vertex-deletion satisfies the finite bound. -/
theorem vcDim_bound_of_delete (H : SimpleGraph I) (v : I) [Fintype {i : I // i ≠ v}]
    (hP : FiniteBound (H.comap (Embedding.subtype (· ≠ v)))) :
    ∃ C : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (¬∃ f : I ↪ V, H = G.comap f) →
      (neighborhoods G).vcDim ≤ C * (Nat.log 2 (homSize G) + 1) := by
  classical
  obtain ⟨C,hC⟩ := vcDim_bound_of_no_trace hP
  refine ⟨C,?_⟩
  intro V _ _ G hno
  apply hC G (fun i => decide (H.Adj i.val v))
  exact fun h => hno (WithTrace.embed H v (by simp) h)

end Erdos61
