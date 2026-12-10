import FormalConjecturesUtil

/-! Compact input face for the moving-curve obstruction; `SceneDataBuild14` constructs it
from actual finite configurations. The generic tests use the iterated real-copy germs. -/
namespace Erdos101.SceneData14
open Filter EuclideanGeometry Matrix MvPolynomial Finset
open scoped Matrix
noncomputable section

abbrev U := hyperfilter ℕ
abbrev C₁ := Germ (U : Filter ℕ) ℂ
abbrev C₂ := Germ (U : Filter ℕ) C₁
abbrev hom (p : ℝ²) : Fin 3 → ℝ := ![p 0, p 1, 1]
abbrev area (p q r : ℝ × ℝ) := (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)

/-- A finite window, with actual geometry retained on every padded copy. -/
structure Frame where
  E : Type
  A : Type
  R : Type
  [eFin : Fintype E]
  [aFin : Fintype A]
  [rFin : Fintype R]
  [eSome : Nonempty E]
  [aSome : Nonempty A]
  [rSome : Nonempty R]
  pin : E → A
  row : Fin 3 → E → R
  static : A ↪ ℝ²
  point : ℕ → R → ℝ²
  host : Set ℝ²
  cap : NonCollinearFor 5 host
  memA : ∀ a, static a ∈ host
  memR : ∀ t r, point t r ∈ host
  inject : ∀ t, Function.Injective (Sum.elim static (point t))
  distinct : ∀ e, Function.Injective fun j => row j e
  pair : ∀ j k, j ≠ k → Function.Injective fun e => (row j e,row k e)
  tagpair : ∀ j, Function.Injective fun e => (pin e,row j e)
  collin : ∀ t e, Collinear ℝ (insert (static (pin e)) (Set.range fun j => point t (row j e)))
  pkt : E → Finset (A ⊕ R)
  real_packet : ∀ t (F : Finset E),
    let p := fun u : A⊕R => let q := Sum.elim static (point t) u; (q 0,q 1)
    Function.Injective p ∧ Set.InjOn pkt F ∧
      ∀ e∈F,(pkt e).card = 4 ∧ (∀ j,Sum.inr (row j e)∈pkt e) ∧
        ∀ v∈pkt e,∀ w∈pkt e,v≠w → ∀ z,z∈pkt e ↔ area (p v) (p w) (p z)=0

attribute [instance] Frame.eFin Frame.aFin Frame.rFin Frame.eSome Frame.aSome Frame.rSome
abbrev Frame.Sites (B:Frame) := B.A ⊕ B.R
abbrev Frame.coords (B:Frame) (t:ℕ) (u:B.Sites) : ℝ×ℝ :=
  let q := Sum.elim B.static (B.point t) u; (q 0,q 1)
lemma Frame.real_static_pair (B:Frame) (F:Finset B.E) (j:Fin 3) :
    Set.InjOn (fun e => (B.pin e,(Sum.inr (B.row j e) : B.Sites))) F := by
  intro e _ f _ h
  exact B.tagpair j (Prod.ext (congrArg (Prod.fst (β:=B.Sites)) h)
    (Sum.inr.inj (congrArg (Prod.snd (α:=B.A)) h)))

variable {σ : Type} (B : ℕ → Frame)
abbrev Rows := ∀ i,(B i).R
abbrev Events := ∀ i,(B i).E
abbrev Hubs := ∀ i,(B i).A
abbrev slot (j:Fin 3) (e:Events B) : Rows B := fun i => (B i).row j (e i)
abbrev hub (e:Events B) : Hubs B := fun i => (B i).pin (e i)
abbrev sx (a : Hubs B) : C₁ := Germ.ofFun fun i => ((B i).static (a i) 0:ℂ)
abbrev sy (a : Hubs B) : C₁ := Germ.ofFun fun i => ((B i).static (a i) 1:ℂ)
abbrev Poly := ∀ i,(B i).R → Fin 3 → MvPolynomial σ ℂ
abbrev Seed (σ:Type) := ℕ → ℕ → σ → ℂ
abbrev value (s:Seed σ) (p:Poly (σ:=σ) B) (x:Rows B) (t:ℕ) (j:Fin 3) : C₁ :=
  Germ.ofFun fun i => eval (s i t) (p i (x i) j)
abbrev raw (s:Seed σ) (p:Poly (σ:=σ) B) (x:Rows B) (j:Fin 3) : C₂ :=
  Germ.ofFun fun t => value B s p x t j
abbrev det₃ {F : Type*} [CommRing F] (u v w : Fin 3 → F) := det (Matrix.of ![u,v,w])

structure Family where
  σ : Type
  [varFin : Fintype σ]
  scene : ℕ → Frame
  K : ℕ
  pos : 0 < K
  hot : ∀ i, (Fintype.card (scene i).Sites)^2 ≤ K*Fintype.card (scene i).E
  large : ∀ m : ℕ, ∀ᶠ i in U, m ≤ Fintype.card (scene i).Sites
  s : Seed σ
  p : Poly (σ:=σ) scene
  deg : ∀ x:Rows scene, ∀ j i, (p i (x i) j).totalDegree ≤ 4
  test : ∀ x:Rows scene, ∀ t:Finset ℕ, t.card = 4+1 → ∀ᶠ i in U,
    ∀ c:Fin 3→ℂ, c≠0 → ∃ u∈t, ∑ j,c j*eval (s i u) (p i (x i) j) ≠ 0
  generic_det : ∀ e:Events scene, ∀ a b,
    det₃ ![Germ.const (sx scene (hub scene e)), Germ.const (sy scene (hub scene e)), (1:C₂)]
      (raw scene s p (slot scene a e)) (raw scene s p (slot scene b e)) = 0
  generic_sep : ∀ e:Events scene, ∀ a b, a ≠ b → ∃ d f,
    raw scene s p (slot scene a e) d * raw scene s p (slot scene b e) f ≠
    raw scene s p (slot scene a e) f * raw scene s p (slot scene b e) d
  copy_scale : ∀ t x, ∃ u:C₁ˣ, ∀ j, value scene s p x t j = (u:C₁)*
    Germ.ofFun (fun i => (hom ((scene i).point t (x i)) j : ℂ))

attribute [instance] Family.varFin

private theorem det₃_map {A F:Type*} [CommRing A] [CommRing F] (φ:A→+*F) (u v w : Fin 3 → A) :
    det₃ (φ∘u) (φ∘v) (φ∘w) = φ (det₃ u v w) := by simp [det₃,Matrix.det_fin_three,Function.comp_def]

/-- Function-field transport in exactly the `Register.raw_scalar`, `raw_pre` and curve map
binders. The outputs are explicit matrix determinant tests and nonzero minors. -/
theorem Family.curve_profile (G:Family) {D F:Type*} [Field D] [Field F]
    (ι:D→+*C₂) (κ:C₁→+*D) (hκ:∀x,ι (κ x) = Germ.const x)
    (q:Rows G.scene → Fin 3 → D) (hq:∀ x j,ι (q x j)=raw G.scene G.s G.p x j) (ψ:D→+*F) :
    (∀ (e:Events G.scene) (a b:Fin 3), det₃ ![ψ (κ (sx G.scene (hub G.scene e))),ψ (κ (sy G.scene (hub G.scene e))),1]
      (ψ ∘ q (slot G.scene a e)) (ψ ∘ q (slot G.scene b e)) = 0) ∧
    ∀ (e:Events G.scene) (a b:Fin 3), a≠b → ∃ d f,
      ψ (q (slot G.scene a e) d)*ψ (q (slot G.scene b e) f) ≠
      ψ (q (slot G.scene a e) f)*ψ (q (slot G.scene b e) d) := by
  constructor
  · intro e a b
    let z := ![κ (sx G.scene (hub G.scene e)), κ (sy G.scene (hub G.scene e)),1]
    have hψ : ψ∘z = ![ψ (κ (sx G.scene (hub G.scene e))), ψ (κ (sy G.scene (hub G.scene e))),1] := by
      funext j; fin_cases j <;> simp [z]
    have hι : ι∘z = ![Germ.const (sx G.scene (hub G.scene e)), Germ.const (sy G.scene (hub G.scene e)),1] := by
      funext j; fin_cases j <;> simp [z,hκ]
    have uniq : ∀ x,ι∘q x=raw G.scene G.s G.p x := fun x => funext (hq x)
    rw [←hψ,det₃_map]
    suffices hz : det₃ z (q (slot G.scene a e)) (q (slot G.scene b e)) = 0 by rw [hz,map_zero]
    apply ι.injective; rw [map_zero,←det₃_map,hι,uniq,uniq]; exact G.generic_det e a b
  · intro e a b hab
    obtain ⟨d,f,hn⟩ := G.generic_sep e a b hab
    refine ⟨d,f,?_⟩; rw [←map_mul,←map_mul]
    apply ψ.injective.ne; intro h; apply hn
    simpa only [map_mul,hq] using congrArg ι h

theorem Family.copy_profile (G:Family) {T:Type*} [CommRing T] (t:ℕ)
    (ev:T→+*C₁) (q:Rows G.scene→Fin 3→T)
    (hq:∀ x j,ev (q x j)=value G.scene G.s G.p x t j) : ∀ x,∃ u:C₁ˣ,
    ∀ j,ev (q x j) = (u:C₁)*Germ.ofFun (fun i => (hom ((G.scene i).point t (x i)) j : ℂ)) := by
  intro x; obtain ⟨u,hu⟩ := G.copy_scale t x; exact ⟨u,fun j => (hq x j).trans (hu j)⟩
end
end Erdos101.SceneData14
