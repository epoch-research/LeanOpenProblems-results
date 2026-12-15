import Submission.FIMass
import Submission.FIArith
import Submission.FIAliasSum
import Submission.FIAliases
import Submission.FIGet
import Submission.FISelect
import Submission.FIShift
import Submission.Hot

/-! # Matched spectra of the three remaining inputs -/
noncomputable section
namespace E773
open Filter Finset
namespace FI

private lemma rel {u v x y : ℤ} {l : ℕ} {a b t : ℝ}
    (hx : (l:ℝ)*a=x) (hy : (l:ℝ)*b=y) :
    (l:ℝ)*((v:ℝ)*(a+u*t) - u*(b+v*t))= ((v*x-u*y : ℤ):ℝ) := by
  push_cast; rw [← hx,← hy]; ring

private lemma links {r m n K : ℕ} {f g h : Fn} {p : ZZ} {t : ℤ}
    (hr : 0 < r) (hp : Good r K p) (ht : t ∈ bs m) (ht' : t ≠ 0)
    (hw : Witness n K p t f g h) :
    HitAt r m n K f g (p.1,p.2,2*t) ∧ HitAt r m n K f h (p.1+p.2,p.1-p.2,t) := by
  obtain ⟨θ,a,b,c,l,hl,hk,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,hf,hg,hh⟩ := hw
  obtain ⟨hp,_,hv,hw⟩ := hp
  have hv' : pyV p ≠ 0 := by intro e; rw [e,abs_zero,mul_zero] at hv; exact (by positivity : (0:ℤ)<(r:ℤ)^2).not_ge hv
  have hw' : pyW p ≠ 0 := by intro e; rw [e,abs_zero,mul_zero] at hw; exact (by positivity : (0:ℤ)<(r:ℤ)^2).not_ge hw
  have hu : pyU p ≠ 0 := by
    intro e
    unfold pyU at e
    apply hv'; unfold pyV; nlinarith
  have hbound := (mem_shell.mp hp).2
  rw [mem_bs] at ht
  simp only [HitAt, Prod.mk.eta, mem_box, mem_bs]
  constructor
  · exact ⟨⟨by omega, by omega⟩, by omega, by omega, hu, hv',
      _, _, hf, hg, l,hl,hk,_, rel hx hy⟩
  · have eu : pyU (p.1+p.2,p.1-p.2) = 2 * pyU p := by unfold pyU; dsimp; ring
    have ew : pyV (p.1+p.2,p.1-p.2) = 2 * pyW p := by unfold pyV pyW; dsimp; ring
    rw [eu,ew]
    refine ⟨⟨by omega, by omega⟩, by omega, ht', mul_ne_zero (by decide) hu,
      mul_ne_zero (by decide) hw', a + pyU p * θ, c + pyW p * θ, ?_, ?_, l, hl, hk,
      2*(pyW p*x-pyU p*z), ?_⟩
    · rwa [show 2*pyU p*t = pyU p*(2*t) by ring]
    · rwa [show 2*pyW p*t = pyW p*(2*t) by ring]
    · push_cast; rw [← hx, ← hz]; ring

variable [Scale]

theorem Matched.links_out {f g h : Fam} (hm : Matched f g h) : Linked f g ∧ Linked f h := by
  obtain ⟨S,K,hk,hs,he⟩ := hm
  let a : ZZ × ℤ → Triple := fun s => (s.1.1,s.1.2,2*s.2)
  let b : ZZ × ℤ → Triple := fun s => (s.1.1+s.1.2,s.1.1-s.1.2,s.2)
  have ha : Function.Injective a := by
    rintro ⟨⟨x,y⟩,t⟩ ⟨⟨u,v⟩,w⟩; simp [a]; omega
  have hb : Function.Injective b := by
    rintro ⟨⟨x,y⟩,t⟩ ⟨⟨u,v⟩,w⟩; simp [b]; omega
  refine ⟨⟨fun i => (S i).image a, K,hk,?_,?_⟩,⟨fun i => (S i).image b,K,hk,?_,?_⟩⟩
  · simpa [sz,card_image_of_injective _ ha] using hs
  · filter_upwards [he,R_pos] with i hi hr
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hc,ht,ht',hw⟩ := hi p hp
    exact (links hr hc ht ht' hw).1
  · simpa [sz,card_image_of_injective _ hb] using hs
  · filter_upwards [he,R_pos] with i hi hr
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hc,ht,ht',hw⟩ := hi p hp
    exact (links hr hc ht ht' hw).2
end FI

theorem extraction [Scale] {W : Weights} (hw : BddW W) : Extraction W := by
  intro f g h v hf hg hh hv hl
  exact (FI.matched (FI.aliases FI.good_sizes FI.good_count FI.alias_sum)
    (FI.get_witness FI.good_sizes FI.mass_bounds) hf hg hh
    (FI.tri_hot hf hg hh hv (L_to_hot hw hf hg hh hv hl))).links_out
end E773
