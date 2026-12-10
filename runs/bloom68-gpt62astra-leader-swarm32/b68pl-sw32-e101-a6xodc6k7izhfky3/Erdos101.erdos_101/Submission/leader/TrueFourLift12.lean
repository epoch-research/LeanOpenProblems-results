import Submission.LiftData12
import Submission.Windows13


namespace Erdos101.LiftData12
open FourLift FourLift.Web FourLift.Web.Core
open scoped Classical
variable {F L : Type*} [Field F] {κ ρ:ℕ→Type*} [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)]
  [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)] {p:L→Fin 3→F} (D:LiftData12 p κ ρ)

noncomputable def original (n:ℕ) : FourLift.Web F (κ n) (ρ n) where
  x := D.slot n
  distinct := D.distinct n
  linear := fun {_ _ _ _} h h1 h2 h3 h4=>D.linear n h h1 h2 h3 h4
  a := fun e r=>(D.models n e r).choose
  b := fun e r=>(D.models n e r).choose_spec.choose

@[simp] theorem mem_ends {n:ℕ} (e:ρ n) (x:κ n) : x∈(D.original n).ends e ↔ x∈Set.range (D.slot n e) := by
  simp [FourLift.Web.ends,original,Set.mem_range]

theorem degree_all (n:ℕ) (x:κ n) : 3*D.level n ≤ ((D.original n).star Finset.univ x).card := by
  convert D.degree n x using 1
  apply congrArg Finset.card; ext e; simp [FourLift.Web.star,RobustCatalog.Trim.star,original]

noncomputable def initial (n:ℕ) : (D.original n).Core (3*D.level n) where
  V := Finset.univ
  E := Finset.univ
  endpoints := fun _ _=>Finset.subset_univ _
  degree := fun x _=>D.degree_all n x

theorem actual (n:ℕ) : Actual (W:=D.original n) (fun x=>p (D.name n x)) where
  models e r := (D.models n e r).choose_spec.choose_spec
  nonzero := D.zeroFree n
  apart := D.apart n
  secant e i j h x a b hh := (D.mem_ends e x).2 (D.secant _ _ _ _ h x a b hh)


theorem ratio_after_cut {K:Type*} [Field K] [CharZero K] [Algebra K F] {n:ℕ}
    {C:(D.original n).Core (D.level n)} {P:Finset (ρ n)} (B:C.Cut D.M P)
    (budget:16*C.damage P ≤ D.level n*D.level n) (sc:B.G.V→Fˣ)
    (hc:∀ i:B.G.Rows, ∃ a b:K, algebraMap K F a=(B.G.H.twist sc).a i ∧ algebraMap K F b=(B.G.H.twist sc).b i) :
    ∃ U:Submodule K F, ∃ _:FiniteDimensional K U, Module.finrank K U ≤ (3*(4*Fintype.card Perm*D.M)^2+1)^32 ∧
      ∀ x:κ n, ∀ a b:Fin 3,p (D.name n x) b≠0 → ∃t∈U,t≠0 ∧ (p (D.name n x) a / p (D.name n x) b)*t∈U := by
  have hk : 2≤D.level n := (by omega : 2≤n+2).trans (D.growth n)
  obtain ⟨U,hF,hd,hh⟩ := B.ratio_original (D.initial n) hk (by omega) (D.order n) budget
    (fun x=>p (D.name n x)) (D.actual n) sc hc
  exact ⟨U,hF,hd,fun x=>hh x (Finset.mem_univ x)⟩

end Erdos101.LiftData12
