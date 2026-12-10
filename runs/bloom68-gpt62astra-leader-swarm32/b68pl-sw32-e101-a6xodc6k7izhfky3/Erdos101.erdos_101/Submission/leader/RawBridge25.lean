import Submission.FinitePictures25
import Submission.SceneFamily14

/-! The common finite primary obstruction feeds the pinned-motion family. -/

open scoped Classical EuclideanGeometry
open EuclideanGeometry Finset
namespace Erdos101.FinitePictures25

noncomputable def Sample.raw {K n m : ℕ} (D : Sample K n m) (hm : 0 < m) : SceneFamily14.Raw K n m := by
  classical
  letI : DecidableEq (Fin D.v) := fun a b => Classical.propDecidable (a = b)
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let H := Fin m × Fin D.e
  let a (h : H) := D.stat h.2
  let b (h : H) (j : Fin 3) := D.xy (h.1,D.row h.2 j)
  have hocc (v : Fin D.v) : v∈(univ : Finset (Fin D.v)) ↔
      ∃ e∈(univ : Finset (Fin D.e)),∃j,D.row e j=v := by
    constructor
    · intro _; obtain ⟨e,j,hj⟩ := D.data.occ v; exact ⟨e,mem_univ _,j,hj⟩
    · intro _; exact mem_univ _
  have hinj (h : H) : Function.Injective (b h) := by
    intro i j he
    exact D.data.distinct h.2 (congrArg Prod.snd (D.xy.injective he))
  have hp := TemplatePrep14.pictures_of_realizes (univ : Finset H) a b univ D.row univ D.stat D.xy D.sites
    hocc (fun u e _ => ⟨(u,e),mem_univ _,rfl,fun _ => rfl⟩) D.data.cap
    (fun z _ => D.data.static_mem z.2) (fun z _ j => D.data.moving_mem z.1 _)
    (fun z _ z' _ j => D.data.sep z'.1 z.2 _) (fun z _ => hinj z) (fun z _ => D.data.onLine z.1 z.2)
  exact { E := Fin D.e, V := Fin D.v, marks := univ, verts := univ, row := D.row, anchor := D.stat,
          label := fun i p => D.xy (i,p), host := D.sites, pictures := hp,
          pair := fun i j hij => (D.data.moving_pair i j hij).injOn,
          static_pair := fun i => (D.data.static_pair i).injOn,
          rows_le := by simpa using D.row_bound, anchors_le := D.stat_bound,
          hot := by simpa using D.dense }

theorem sparse_of_no_raw (h : ∀K:ℕ, 0<K → ∃N:ℕ,∀n m : ℕ, N≤n → N ≤ m → SceneFamily14.Raw K n m → False) : Sparse := by
  intro K hK
  obtain ⟨N,hN⟩ := h K hK
  exact ⟨N+1,fun n m hn hm => ⟨fun X => hN n m (by omega) (by omega) (X.raw (by omega))⟩⟩

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.Sample.raw
#print axioms Erdos101.FinitePictures25.sparse_of_no_raw
