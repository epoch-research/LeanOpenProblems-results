import Submission.Transport

/-! # Adding one level of markers

At level `a`, the lower-level vertices indexed by masters agreeing with our prefix form
an induced subgraph of a blow-up of the shift graph.  For each key `k` we take a set of
colored twins whose old neighbors are exactly the markers indexed by the `k`-fiber of
the source map. The new markers and test vertices are chosen from these twins.
-/

universe u
namespace Erdos595.Fusion
open Erdos595.Sizes
variable {A I K V : Type u} [LinearOrder A] [LinearOrder I]

private def coneSet {a : A} (p : Prior a (Data A I K V)) (k : K) : Set V :=
  {v | ∃ (b : A) (hb : b < a) (m : Master A I K) (t : Tag I),
    Past p m ∧ (p b hb).x (m,t) = v ∧ m a t.src = k}

variable {H : Host A K (Site A I K)} {c : H.V → H.V → ℕ} {a : A}
    {p : Prior a (Data A I K H.V)}

private theorem cone_level (hp : ∀ b hb, Good H c b (restrict p hb) (p b hb)) (k : K) (x : H.V) :
    x ∈ coneSet p k → H.lev x < a := by
  rintro ⟨b, hb, m, t, _, rfl, _⟩
  rwa [(hp b hb).level]

private theorem mem_cone_iff (hp : ∀ b hb, Good H c b (restrict p hb) (p b hb)) (k : K)
    (b : A) (hb : b < a) (m : Master A I K) (t : Tag I) (hm : Past p m) :
    (p b hb).x (m, t) ∈ coneSet p k ↔ m a t.src = k := by
  constructor
  · rintro ⟨b', hb', m', t', _, he, hk⟩
    have hbb : b' = b := ((hp b' hb').level _).symm.trans
      ((congrArg H.lev he).trans ((hp b hb).level _))
    subst b'
    have he' := (p b hb).x.injective he
    cases he'
    exact hk
  · exact fun hk ↦ ⟨b, hb, m, t, hm, rfl, hk⟩

private theorem no_shift_triangle {J : Type*} [Preorder J] {a₁ b₁ a₂ b₂ a₃ b₃ : J}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃)
    (h₁₂ : b₁ = a₂ ∨ b₂ = a₁) (h₁₃ : b₁ = a₃ ∨ b₃ = a₁)
    (h₂₃ : b₂ = a₃ ∨ b₃ = a₂) : False := by
  rcases h₁₂ with rfl | rfl <;> rcases h₁₃ with h | h <;> rcases h₂₃ with h' | h' <;>
    subst_vars <;> order
private theorem edge_shift (hp : ∀ b hb, Good H c b (restrict p hb) (p b hb))
    {b d : A} (hb : b < a) (hd : d < a) (m n : Master A I K) (t s : Tag I)
    (hm : Past p m) (hn : Past p n) (he : H.G.Adj ((p b hb).x (m,t)) ((p d hd).x (n,s))) :
    t.tgt = s.src ∨ s.tgt = t.src := by
  rcases lt_trichotomy b d with h | rfl | h
  · have hc := ((hp d hd).cross b h n s m t (fun j hj => hm j (lt_trans hj hd))).mp he.symm
    rw [hm d hd, hn d hd] at hc
    exact .inr ((p d hd).e.injective hc)
  · exact False.elim <| H.indep (((hp b hb).level (m,t)).trans ((hp b hd).level (n,s)).symm) he
  · have hc := ((hp b hb).cross d h m t n s (fun j hj => hn j (lt_trans hj hb))).mp he
    rw [hm b hb, hn b hb] at hc
    exact .inl ((p b hb).e.injective hc)

private theorem cone_triangle_free (hp : ∀ b hb, Good H c b (restrict p hb) (p b hb)) (k : K)
    (x y z : H.V) : x ∈ coneSet p k → y ∈ coneSet p k → z ∈ coneSet p k →
    H.G.Adj x y → H.G.Adj y z → ¬ H.G.Adj x z := by
  rintro ⟨b,hb,m,t,hm,rfl,-⟩ ⟨d,hd,n,s,hn,rfl,-⟩ ⟨e,he,l,u,hl,rfl,-⟩ hxy hyz hxz
  exact no_shift_triangle t.lt s.lt u.lt (edge_shift hp hb hd m n t s hm hn hxy)
    (edge_shift hp hb he m l t u hm hl hxz) (edge_shift hp hd he n l s u hn hl hyz)

/-- Extend a prefix satisfying `Good` at each earlier index. -/
theorem exists_good [Nonempty (Site A I K)] (H : Host A K (Site A I K)) (c : H.V → H.V → ℕ)
    (uni : Uni A I K) (a : A) (p : Prior a (Data A I K H.V))
    (hp : ∀ b hb, Good H c b (restrict p hb) (p b hb)) : ∃ d, Good H c a p d := by
  classical
  obtain ⟨f, hlev, hadj, hcol⟩ := H.cone a (coneSet p) (cone_level hp) (cone_triangle_free hp) c
  let z₀ : Site A I K := Classical.arbitrary _
  let w (k : K) : H.V := f (k, z₀)
  let x : Site A I K ↪ H.V :=
    (⟨fun z => (z.1 a z.2.tgt, z), fun _ _ h => congrArg Prod.snd h⟩ : Site A I K ↪ K × Site A I K).trans f
  let row (m : Master A I K) (t : Tag I) (b : A) : ℕ :=
    if hb : b < a then c (w (m a t.src)) ((p b hb).x (m,t)) else 0
  obtain ⟨e, he⟩ := exists_transport uni p row
  refine ⟨⟨e, x, w, row⟩, ⟨fun z => hlev _ _, ?_, ?_, ?_, ?_, he⟩⟩
  · intro b hb m t n s hn
    exact (hadj _ _ _ (((hp b hb).level _).trans_lt hb)).trans ((mem_cone_iff hp _ b hb n s hn).trans eq_comm)
  · intro b hb m t n s hn h
    change c (f (m a t.tgt, (m,t))) _ = row n s b
    rw [show row n s b = c (w (n a s.src)) ((p b hb).x (n,s)) by simp [row, hb], ← h]
    exact hcol _ _ _ _ ((mem_cone_iff hp _ b hb n s hn).2 h.symm)
  · intro b hb m t hm
    exact (hadj _ _ _ (((hp b hb).level _).trans_lt hb)).mpr ((mem_cone_iff hp _ b hb m t hm).2 rfl)
  · intro b hb m t hm
    simp [row, hb]

end Erdos595.Fusion
