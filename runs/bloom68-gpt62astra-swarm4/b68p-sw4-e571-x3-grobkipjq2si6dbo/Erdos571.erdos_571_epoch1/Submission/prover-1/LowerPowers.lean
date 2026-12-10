import Submission.LowerPattern
import Submission.Hosts

/-! A uniform lower bound for large powers of rooted finite graphs. -/

open Finset Fintype SimpleGraph MvPolynomial Filter

namespace Erdos571.AlgebraicLower

/-- Lift a local vertex into the chosen petal, fixing the roots. -/
def petal {a r t : ℕ} (j : Fin t) : Fin r ⊕ Fin a → Vertices a r t :=
  Sum.map id (Prod.mk j)

/-- `H` has `b` distinct edges supported on each part (the common `r` roots and its
own `a` private vertices), and all these edges are mutually distinct. No other hypotheses,
in particular no graph isomorphisms between the parts, are required. -/
def EdgesOnPetals {a r t : ℕ} (H : SimpleGraph (Vertices a r t)) (b : ℕ) : Prop :=
  ∃ tail head : Fin t × Fin b → Fin r ⊕ Fin a,
    (∀ e : Fin t × Fin b, H.Adj (petal e.1 (tail e)) (petal e.1 (head e))) ∧
    Function.Injective (fun e : Fin t × Fin b => s(petal e.1 (tail e), petal e.1 (head e)))

private abbrev LeftVertex (_a b : ℕ) (K : Type) := Fin b → K
private abbrev FreeVertex (a b : ℕ) (K : Type) := Fin (b-a) → K
private abbrev HostVertex (a b : ℕ) (K : Type) :=
  LeftVertex a b K ⊕ FreeVertex a b K × (Fin a → K)

private def coordIndex {a b : ℕ} (hab : a ≤ b) : Coord a b ≃ Fin b :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hab))

private def rawCoordinates {a b : ℕ} {K : Type} (hab : a ≤ b) : HostVertex a b K → Coord a b → K
  | .inl v => v ∘ coordIndex hab
  | .inr (f,z) => Sum.elim f z

private lemma injective_side_coord {a b : ℕ} {K : Type} (hab : a ≤ b) :
    Function.Injective (fun v : HostVertex a b K => (v.isLeft, rawCoordinates hab v)) := by
  intro v w h
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      apply congrArg Sum.inl
      funext i
      simpa [rawCoordinates] using congrFun (congrArg Prod.snd h) ((coordIndex hab).symm i)
    | inr w => simp at h
  | inr v =>
    cases w with
    | inl w => simp at h
    | inr w =>
      apply congrArg Sum.inr
      apply Prod.ext <;> funext i
      · exact congrFun (congrArg Prod.snd h) (Sum.inl i)
      · exact congrFun (congrArg Prod.snd h) (Sum.inr i)

private def hostPoly {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {a b r : ℕ} (hab : a ≤ b) (c : Coeffs k a b r → K)
    (v : LeftVertex a b K) (u : FreeVertex a b K) : Fin a → K :=
  graphValue c (Sum.elim (v ∘ coordIndex hab) u)

private lemma orient_edge {a b : ℕ} {K J : Type}
    (f : LeftVertex a b K → FreeVertex a b K → Fin a → K) (w : J → HostVertex a b K)
    {u v : J} (ha : (incidenceHost f).Adj (w u) (w v)) :
    ∃ (l r : J) (x : LeftVertex a b K) (y : FreeVertex a b K),
      s(u,v) = s(l,r) ∧ w l = .inl x ∧ w r = .inr (y, f x y) := by
  rcases h₁ : w u with x | ⟨y,z⟩ <;> rcases h₂ : w v with x' | ⟨y',z'⟩ <;> rw [h₁, h₂] at ha
  · exact False.elim ha
  · exact ⟨u,v,x,y',rfl,h₁,ha ▸ h₂⟩
  · exact ⟨v,u,x',y,Sym2.eq_swap,h₂,ha ▸ h₁⟩
  · exact False.elim ha

private def picked {a r s t : ℕ} (f : Fin s → Fin t) : Vertices a r s → Vertices a r t :=
  Sum.map id (Prod.map f id)

private lemma picked_petal {a r s t : ℕ} (f : Fin s → Fin t) (j : Fin s) (v : Fin r ⊕ Fin a) :
    picked f (petal j v) = petal (f j) v := by cases v <;> rfl

private lemma rose_realization {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {a b r t : ℕ} (hab : a ≤ b) (u : Fin a) (H : SimpleGraph (Vertices a r t))
    (c : Coeffs k a b r → K) (f : H.Copy (incidenceHost (hostPoly hab c)))
    (hpet : EdgesOnPetals H b) (co : Coord a b) (z : Fin (sampleSize b r) → K)
    (J : Fin (sampleSize b r) → Fin t) (hJ : Function.Injective J)
    (hz : ∀ j, z j = rawCoordinates hab (f (.inr (J j,u))) co) :
    ∃ (x : Vertices a r (sampleSize b r) × Coord a b → K)
      (l v : Fin (sampleEdges b r) → Vertices a r (sampleSize b r)),
      (∀ i, z i = x (.inr (i,u),co)) ∧
      Function.Injective (fun e => patternInput x (l e) (v e)) ∧
      (∀ (e : Fin (sampleEdges b r)) (i : Fin a),
        x (v e, .inr i) = graphValue c (patternInput x (l e) (v e)) i) := by
  classical
  obtain ⟨tail,head,hA,hI⟩ := hpet
  let E := Fin (sampleEdges b r)
  let V := Vertices a r (sampleSize b r)
  let q : E ≃ Fin (sampleSize b r) × Fin b := finProdFinEquiv.symm
  let g (e : E) := (J (q e).1, (q e).2)
  have hg : Function.Injective g := by
    intro i j h
    exact q.injective (Prod.ext (hJ (congrArg Prod.fst h)) (congrArg (Prod.snd : Fin t × Fin b → Fin b) h))
  let w : V → HostVertex a b K := f ∘ picked J
  let m (e : E) : V := petal (q e).1 (tail (g e))
  let n (e : E) : V := petal (q e).1 (head (g e))
  have hA' (e : E) : (incidenceHost (hostPoly hab c)).Adj (w (m e)) (w (n e)) := by
    simpa [w, m, n, g, picked_petal] using f.toHom.map_adj (hA (g e))
  choose l v X Y hed hl hv using fun e => orient_edge _ w (hA' e)
  let x (p : V × Coord a b) := rawCoordinates hab (w p.1) p.2
  have hinput (e : E) : patternInput x (l e) (v e) =
        Sum.elim (X e ∘ coordIndex hab) (Y e) := by
    funext d
    rcases d with d | d <;> simp [patternInput, x, hl, hv, rawCoordinates]
  refine ⟨x, l, v, hz, ?_, ?_⟩
  · intro e e' he
    dsimp only at he
    rw [hinput, hinput] at he
    have hX : X e = X e' := by
      funext i; simpa using congrFun he (Sum.inl ((coordIndex hab).symm i))
    have hY : Y e = Y e' := funext (fun i => congrFun he (.inr i))
    have hedp : s(w (m e), w (n e)) = s(w (m e'), w (n e')) := by
      rw [← Sym2.map_mk w, hed e, Sym2.map_mk, hl, hv,
        ← Sym2.map_mk w (m e') (n e'), hed e', Sym2.map_mk, hl, hv, hX, hY]
    change s(f (picked J (m e)), f (picked J (n e))) = s(f (picked J (m e')), f (picked J (n e'))) at hedp
    have ha := (Sym2.eq_iff.mp hedp).imp (And.imp (fun hh => f.injective hh) (fun hh => f.injective hh))
      (And.imp (fun hh => f.injective hh) (fun hh => f.injective hh))
    apply hg
    apply hI
    apply Sym2.eq_iff.mpr
    simpa [m,n,picked_petal,g] using ha
  · intro e i
    rw [hinput]
    simp [x, hv, rawCoordinates, hostPoly]

/-- Large multiplicities of an `a`-vertex clean extension with `b` distinct edges
force a lower bound of `Ω(n^(2-a/b))`. This form of the Bukh--Conlon lower bound on
graph powers does not require any balance condition. -/
theorem power_lower {a b r : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ H : SimpleGraph (Vertices a r t), EdgesOnPetals H b →
      Asymptotics.IsBigO atTop (fun n : ℕ => (n:ℝ)^(2 - (a:ℝ)/b))
        (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes ((sampleEdges b r)^2 + 1)
  have : Fact p.Prime := ⟨hp'⟩
  let k := ZMod p
  have hcard : (sampleEdges b r)^2 < Fintype.card k := by simpa [k] using hp
  let u : Fin a := ⟨0,ha⟩
  obtain ⟨Q,hQ,n,hn⟩ := pattern_bound hab hcard u
  refine ⟨2*n^b+1, ?_⟩
  intro t hlarge H hpet
  apply isBigO_of_generic_free H (by omega : b ≠ 0) hab hQ (fun _ c => hostPoly hab c)
  intro m c _ hc ⟨f⟩
  let K := GaloisField p m
  let w (j : Fin t) := f (.inr (j,u))
  let S (co : Coord a b) := univ.image (fun i => rawCoordinates hab (w i) co)
  have hS (co : Coord a b) : (S co).card ≤ n := by
    apply hn K c co _ hc
    intro z hzS hzI
    have hJ (i : _) : ∃ j : Fin t, z i = rawCoordinates hab (w j) co := by
      simpa [S, eq_comm] using hzS i
    choose J hJ using hJ
    have ji : Function.Injective J := by
      intro i j h; apply hzI; rw [hJ i,hJ j,h]
    exact rose_realization hab u H c f hpet co z J ji hJ
  let g (j : Fin t) : Bool × ((i : Coord a b) → S i) :=
    ((w j).isLeft, fun i => ⟨rawCoordinates hab (w j) i, mem_image_of_mem _ (mem_univ j)⟩)
  have hg : Function.Injective g := by
    intro i j hij
    have h₁ := congrArg Prod.fst hij
    have h₂ := congrArg Prod.snd hij
    have hv : w i = w j := injective_side_coord hab (Prod.ext h₁ (funext fun l => congrArg Subtype.val (congrFun h₂ l)))
    exact congrArg Prod.fst (Sum.inr.inj (f.injective hv))
  have hc' := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_coe] at hc'
  have hprod := univ.prod_le_pow_card (fun i => (S i).card) n (fun i _ => hS i)
  simp only [card_univ, Coord, Fintype.card_sum, Fintype.card_fin, Nat.sub_add_cancel hab] at hprod
  change (∏ i, (S i).card) ≤ n^b at hprod
  omega

end Erdos571.AlgebraicLower
