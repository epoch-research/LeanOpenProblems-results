import Submission.RemoteGeomPrefix
import Submission.GuardedCellCount

/-! Concrete local inputs for the guarded `(pR)²` layout. -/
noncomputable section
namespace Erdos66.GuardedCell
open Finset Geom.Remote
variable (F : Family) (lo hi stage : ℕ → ℕ)

/-- There is one free field abscissa and two free repeat digits. This counts
literal natural digits in `[0,(pR)^2)`, without summing over labels. -/
theorem remote_single_card (f i : ℕ) : (single (layout F lo hi stage) f i).card = F.p f*(F.R f)^2 := by
  classical
  let encD (u : ZMod (F.p f) × Fin (F.R f) × Fin (F.R f)) : Dig (F.p f) (F.R f) :=
    ⟨u.1,u.2.1,ordinate (F.seed f) (tag F f i) u.1,u.2.2⟩
  let enc := fun u => (encD u).pack
  have inj : Function.Injective enc := by
    intro u v he
    have e : encD u=encD v := by simpa only [enc,unpack_pack] using congrArg (unpack (F.p f) _ (F.hR f)) he
    exact Prod.ext (congrArg Dig.x e) (Prod.ext (congrArg Dig.hx e) (congrArg Dig.hy e))
  have eq : single (layout F lo hi stage) f i = univ.image enc := by
    ext d; constructor
    · intro hd; obtain ⟨hr,hm⟩ := mem_filter.mp hd
      let a := unpack (F.p f) (F.R f) (F.hR f) d
      change a.y = ordinate _ _ a.x at hm
      refine mem_image.mpr ⟨(a.x,a.hx,a.hy),mem_univ _,?_⟩
      have e : encD (a.x,a.hx,a.hy)=a := Dig.ext rfl rfl hm.symm rfl
      exact (congrArg Dig.pack e).trans (pack_unpack _ (mem_range.mp hr))
    · intro hd; obtain ⟨u,_,rfl⟩ := mem_image.mp hd
      refine mem_filter.mpr ⟨mem_range.mpr (encD u).pack_lt,?_⟩
      change mask _ _ (unpack _ _ _ (encD u).pack); rw [unpack_pack]; rfl
  rw [eq,card_image_of_injective _ inj]; simp [pow_two]

theorem remote_fiber_le (f i j d c : ℕ) (hc : c ≤ 1) :
    ((layout F lo hi stage).fiber f i j d c).card ≤ 4*(F.R f)^2 := by
  by_cases ht : d < (F.p f*F.R f)^2
  · let T := unpack (F.p f) (F.R f) (F.hR f) d
    let b : Bit := ⟨c,by omega⟩
    change ((layout F lo hi stage).fiber f i j d b.val).card ≤ _
    rw [←show T.pack=d from pack_unpack _ ht, fiber_eq]
    exact card_image_le.trans ((card_le_univ _).trans_eq (by simp [Ticket]; ring))
  · simp [fiber_empty_of_ge (show (layout F lo hi stage).M f ≤ d from le_of_not_gt ht)]

theorem remote_localBounds : LocalBounds (layout F lo hi stage) (fun f => F.p f*(F.R f)^2)
    (fun f => 4*(F.R f)^2) (fun _ => 4) :=
  ⟨fun f i _ => (remote_single_card F lo hi stage f i).le,
   fun f i j d c _ _ => remote_fiber_le F lo hi stage f i j d c,
   fun f i j d c k _ _ => degree_le_four F lo hi stage f i j d c k⟩

theorem remote_two_keys {s t n : ℕ} {X : Finset Pair} (h : Windows (layout F lo hi stage) s t)
    (he : X ⊆ (layout F lo hi stage).edges s t n) (hd : Geom.P F.K (hi s) ∣ Geom.P (layout F lo hi stage).M (lo t))
    (v u : Geom.Layout.Key) (hv : ∀ z ∈ X, (layout F lo hi stage).keyAt s z.1=v)
    (hu : ∀ z ∈ X, (layout F lo hi stage).keyAt t z.2=u) : X.card ≤ 4^(hi s-lo t) := by
  simpa [ov,span,layout] using two_keys_read h (remote_localBounds F lo hi stage) he hd v u hv hu

end Erdos66.GuardedCell
