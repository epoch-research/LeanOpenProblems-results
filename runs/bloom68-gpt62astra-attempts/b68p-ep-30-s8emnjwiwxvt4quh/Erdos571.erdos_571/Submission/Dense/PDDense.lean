import Submission.Dense.PDPower
import Submission.Dense.PDUpper

/-! The trimmed page in canonical BC coordinates. New roots have no edges
to other roots. We omit a new center of degree zero if its attachment
shade is unused, so connectedness is preserved without an extra axiom on
the seed. For PB's strictly sparse seeds both shades occur. -/
namespace PP.PD
open SimpleGraph BC
noncomputable section
open Classical
variable {r a : ℕ} (c : Vertex r a → Bool)

abbrev Shades := ↥(Set.range fun n : Fin a => c (.inr n))

def mark : Fin a → Shades c := Set.rangeFactorization _

def rootCount := Fintype.card (Fin r ⊕ Shades c)

def rootEquiv : Fin r ⊕ Shades c ≃ Fin (rootCount c) := Fintype.equivFin _

def densePage (T : SimpleGraph (Vertex r a)) : SimpleGraph (Vertex (rootCount c) a) :=
  step (rootEquiv c) (mark c) T

/-- If both nonroot shades occur then we added exactly two roots. -/
theorem rootCount_of_both (both : ∀ b, ∃ n : Fin a, c (.inr n)=b) : rootCount c=r+2 := by
  have eq : Set.range (fun n : Fin a => c (.inr n))=Set.univ := Set.range_eq_univ.mpr both
  simp [rootCount,Shades,eq]

theorem densePage_edges (T : SimpleGraph (Vertex r a)) : (densePage c T).edgeFinset.card = T.edgeFinset.card+a := step_edge_count ..

theorem densePage_balanced {T : SimpleGraph (Vertex r a)} {b : ℕ} (h : Balanced T b) :
    Balanced (densePage c T) (b+a) := step_balanced _ _ _ h

theorem densePage_connected {T : SimpleGraph (Vertex r a)} (h : T.Connected) : (densePage c T).Connected :=
  step_connected _ _ _ Set.rangeFactorization_surjective h

theorem densePage_bipartite {T : SimpleGraph (Vertex r a)} (hc : Proper T c) : (densePage c T).IsBipartite := by
  let s : Shades c ↪ Bool := Function.Embedding.subtype _
  have h := step_proper (rootEquiv c) s (z:=mark c) (fun _ => rfl) hc
  simpa only [Fintype.card_bool] using (Coloring.mk (G:=densePage c T) (stepColour (rootEquiv c) s c) (fun hh => h hh)).colorable

theorem densePage_power_le_join (T : SimpleGraph (Vertex r a)) (t : ℕ) :
    power (densePage c T) t ⊑ join (power T t) (c ∘ foldVertex) :=
  step_power_le_join (rootEquiv c) (Function.Embedding.subtype _) (fun _ => rfl) T t

/-- For a nonempty root set no page loss is needed, even in the ordinary
upper: each positive power is connected. -/
theorem densePage_upper {T : SimpleGraph (Vertex r a)} (conn : T.Connected) (hc : Proper T c)
    {t : ℕ} (hr : 0 < r) (ht : 0 < t) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (up : Upper (power T t) (2-x)) : Upper (power (densePage c T) t) (2-x/(1+x)) :=
  (join_upper (power_connected conn ht hr) (fun _ _ h => hc ((foldHom T t).map_adj h)) hx hx1 up).of_contained
    (densePage_power_le_join c T t)

end
end PP.PD
