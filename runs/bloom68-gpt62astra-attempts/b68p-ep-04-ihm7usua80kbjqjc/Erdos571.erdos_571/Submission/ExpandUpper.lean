import Submission.Regular
import Submission.Transform
import Submission.UpperAlmost

/-! # Transporting a power-density upper bound through the rooted operation -/

namespace E571

open SimpleGraph

theorem model_mono {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} {S : Shape} {l : ℕ}
    (h : J ⊑ G) (hm : Model S l J) : Model S l G := by
  obtain ⟨g⟩ := h
  obtain ⟨f,ha,hp⟩ := hm
  exact ⟨f.trans g.toEmbedding, fun v => g.toHom.map_rel (ha v), fun i r => g.toHom.map_rel (hp i r)⟩

open scoped Classical in
/-- The anchored path operation transforms the degree excess `e` to `1/(l+2-e)`. -/
theorem upper_expand (F : Rooted) (l t : ℕ) (ht : 0<t) (hF : Nonempty F.E) (e : ℝ)
    (h0 : 0≤e) (h1 : e<1) (U : Upper (F.power t) e) :
    Upper ((F.expand l).power t) (1/((l:ℝ)+2-e)) := by
  let β := 1/((l:ℝ)+2-e)
  have hp : (1:ℝ) < (l:ℝ)+2-e := by linarith [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨K,hK,reg⟩ := dense_regular β (one_div_pos.mpr (by linarith)) (by
    exact (div_lt_iff₀ (by linarith : 0<(l:ℝ)+2-e)).2 (by simpa using hp))
  obtain ⟨C,hC,d₀,am⟩ := almost_model _ l e h0 h1 U K hK
  obtain ⟨C',hC',reg'⟩ := reg C hC d₀
  refine ⟨C',hC',?_⟩
  intro V _ G c hc hd
  obtain ⟨m,J,d,hm,hd₀,hs,hdeg,hpos⟩ := reg' G hd
  exact fits_expand_of_model F hc hF ht (model_mono hm
    (am J d (by simpa using hpos) hd₀ (by simpa [β] using hs) hdeg))

end E571
