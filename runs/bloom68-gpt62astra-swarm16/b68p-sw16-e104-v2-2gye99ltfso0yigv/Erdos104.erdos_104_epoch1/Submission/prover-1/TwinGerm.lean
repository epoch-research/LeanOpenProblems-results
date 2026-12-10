import Submission.TwinRows
/-! Paired circumcircles. -/
namespace Erdos104.TwinRows.GermTransfer
open Filter
variable {I k : Type*} (u : Ultrafilter I)
abbrev L := Germ (u : Filter I) k
abbrev pack (a : I → Pt k) : Pt (L (k:=k) u) :=
  (Germ.ofFun (fun i => (a i).1), Germ.ofFun (fun i => (a i).2))
theorem pack_surjective : Function.Surjective (pack (k:=k) u) := by
  rintro ⟨x,y⟩
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact ⟨fun n => (x n,y n),rfl⟩
theorem pack_eq (a b : I → Pt k) : pack u a = pack u b ↔ ∀ᶠ n in u, a n=b n := by
  simp only [Prod.ext_iff,pack,Germ.coe_eq,Filter.EventuallyEq,eventually_and]
variable [Field k]
theorem tr_star (a b c c' q r : I → Pt k) :
    Star (pack u a) (pack u b) (pack u c) (pack u c') (pack u q) (pack u r) ↔
      ∀ᶠ i in u, Star (a i) (b i) (c i) (c' i) (q i) (r i) := by
  have unit (x y : I → Pt k) : d (pack u x) (pack u y) = 1 ↔ ∀ᶠ n in u, d (x n) (y n)=1 := Germ.coe_eq
  have opp : pack u q + pack u r = pack u a + pack u b ↔ ∀ᶠ n in u, q n + r n = a n + b n :=
    pack_eq u (q+r) (a+b)
  constructor
  · intro h
    filter_upwards [(unit _ _).1 h.qa,(unit _ _).1 h.qb,(unit _ _).1 h.qc,
      (unit _ _).1 h.ra,(unit _ _).1 h.rb,(unit _ _).1 h.rc,opp.1 h.opp] with n h₁ h₂ h₃ h₄ h₅ h₆ e
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,e⟩
  · intro h
    exact ⟨(unit _ _).2 (h.mono fun _ e => e.qa),(unit _ _).2 (h.mono fun _ e => e.qb),
      (unit _ _).2 (h.mono fun _ e => e.qc),(unit _ _).2 (h.mono fun _ e => e.ra),
      (unit _ _).2 (h.mono fun _ e => e.rb),(unit _ _).2 (h.mono fun _ e => e.rc),opp.2 (h.mono fun _ e => e.opp)⟩
theorem tr_fits (a b c c' : I → Pt k) :
    Fits (pack u a) (pack u b) (pack u c) (pack u c') ↔ ∀ᶠ i in u, Fits (a i) (b i) (c i) (c' i) := by
  constructor
  · rintro ⟨q,r,h⟩
    obtain ⟨q,rfl⟩ := pack_surjective _ q
    obtain ⟨r,rfl⟩ := pack_surjective _ r
    exact ((tr_star ..).1 h).mono fun _ hi => hi.fits
  · intro h
    let p i (s : Pt k × Pt k) := Star (a i) (b i) (c i) (c' i) s.1 s.2
    let t i := Classical.epsilon (p i)
    refine ⟨pack u (fun i => (t i).1),pack u (fun i => (t i).2),(tr_star ..).2 ?_⟩
    apply h.mono
    rintro i ⟨q,r,h⟩
    exact Classical.epsilon_spec (p:=p i) ⟨(q,r),h⟩
theorem lift_clean (a a' c c' g g' : I → Pt k) (h : ∀ᶠ i in u, Clean (a i) (a' i) (c i) (c' i) (g i) (g' i)) :
    Clean (pack u a) (pack u a') (pack u c) (pack u c') (pack u g) (pack u g') := by
  intro x y z hx hy hz
  obtain ⟨x,rfl⟩ := pack_surjective _ x
  obtain ⟨y,rfl⟩ := pack_surjective _ y
  obtain ⟨z,rfl⟩ := pack_surjective _ z
  simp only [pack_eq u, ← Ultrafilter.eventually_or]
  filter_upwards [h,(tr_fits ..).1 hx.1,(tr_fits ..).1 hx.2,(tr_fits ..).1 hy.1,
    (tr_fits ..).1 hy.2,(tr_fits ..).1 hz.1,(tr_fits ..).1 hz.2] with i hi hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  exact hi (x i) (y i) (z i) ⟨hx₁,hx₂⟩ ⟨hy₁,hy₂⟩ ⟨hz₁,hz₂⟩
end Erdos104.TwinRows.GermTransfer
