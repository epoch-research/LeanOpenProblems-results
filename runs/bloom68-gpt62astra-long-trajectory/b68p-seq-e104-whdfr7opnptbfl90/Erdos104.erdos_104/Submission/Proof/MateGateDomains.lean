import Submission.Proof.MateGateCharts

/-! Input-only validity test for the finite quotient menu. This is useful if
one wants to find a working index, rather than receive one with a certificate.
Do not solve for a root: evaluate a chart, solve its three *linear* center
systems, and check the nine squared lengths. -/
namespace MateGate
noncomputable section
open Solve Finset SeedAmplify
open scoped Classical

def proposed (v : Fin 6 → ℂ) (g : PChart) := cx (fun b => atPins v (g b).1 / atPins v (g b).2)
def triple (v : Fin 6 → ℂ) (q : ℂ) (i : Fin 3) : Fin 3 → ℂ := ![q,v (first i),v (second i)]
def centerAt (v : Fin 6 → ℂ) (q : ℂ) (i : Fin 3) := decoded (xy3 (triple v q i))

/-- Fixed, root-free rational zero and nonzero tests only. All quantifiers
in these tests are over three-element index types. -/
def Passes (v : Fin 6 → ℂ) (q : ℂ) := (∀ i, den (xy3 (triple v q i)) ≠ 0) ∧
  Function.Injective (centerAt v q) ∧ ∀ i j, sqdist (xy (centerAt v q i)) (xy (triple v q i j))=1

theorem passes_iff (v : Fin 6 → ℂ) (q : ℂ) : Passes v q ↔ Completes v q := by
  constructor
  · rintro ⟨hd,inj,ok⟩; refine ⟨centerAt v q,inj,fun i => ?_⟩
    have h := inj_of_den (hd i)
    have u (j : Fin 3) := (unit_iff ..).mpr (ok i j)
    exact ⟨h.ne (by decide : (0:Fin 3)≠1),h.ne (by decide : (0:Fin 3)≠2),h.ne (by decide : (1:Fin 3)≠2),u 0,u 1,u 2⟩
  · rintro ⟨c,inj,H⟩
    have hi (i : Fin 3) : Function.Injective (triple v q i) := by
      have a := (H i).1; have b := (H i).2.1; have d := (H i).2.2.1
      intro j k he; fin_cases j <;> fin_cases k <;> first | rfl | exact (a he).elim | exact (b he).elim | exact (d he).elim | exact (a he.symm).elim | exact (b he.symm).elim | exact (d he.symm).elim
    have u (i j : Fin 3) : dist (triple v q i j) (c i)=1 := by
      rw [dist_comm]; fin_cases j <;> first | exact (H i).2.2.2.1 | exact (H i).2.2.2.2.1 | exact (H i).2.2.2.2.2
    have hd (i) := unit_den (hi i) (u i)
    have eq : centerAt v q=c := by
      funext i; apply Complex.ext <;> apply (div_eq_iff (hd i)).mpr <;> exact unit_num (fun j => (unit_iff ..).mp (u i j)) _
    exact ⟨hd,eq ▸ inj,fun i j => by rw [eq,← unit_iff]; exact (dist_comm ..).trans (u i j)⟩

/-- No hidden pivot parameter in the domain. On the singleton locus, EVERY
accepted chart works, so enumeration of the menu suffices. -/
def accepted (v : Fin 6 → ℂ) := charts.filter fun g => (∀ b, atPins v (g b).2 ≠ 0) ∧ Passes v (proposed v g)

theorem accepted_spec {v : Fin 6 → ℂ} {p : ℂ} (unique : ∀ q, Completes v q ↔ q=p) :
    (accepted v).Nonempty ∧ ∀ g ∈ accepted v, g.Applies v p := by
  constructor
  · obtain ⟨g,hg,works⟩ := singleton_chart unique
    have eq : proposed v g=p := by apply Complex.ext <;> apply (div_eq_iff (works _).1).mpr <;> exact (works _).2
    exact ⟨g,mem_filter.mpr ⟨hg,fun b => (works b).1,(passes_iff ..).mpr (eq ▸ (unique p).mpr rfl)⟩⟩
  · intro g hg b; obtain ⟨_,nz,pass⟩ := mem_filter.mp hg
    have he := (unique _).mp ((passes_iff ..).mp pass)
    have h := congrArg (xy · b) he; change xy (cx _) b = _ at h; rw [xy_cx] at h
    exact ⟨nz b,(div_eq_iff (nz b)).mp h⟩
end
end MateGate
