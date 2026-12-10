import Submission.PortAttachRich
import Submission.PortAttachPkg

/-!
# Containment of `E713.J` from port placements

`E713.Ports.rich_plant_contains` attaches fresh books to the roots of a
placement with two witnesses per link. `E713.Ports.package_plant_contains`
uses the reserved book and co-witness of each selected protected package,
starting with just one placement witness per link. Both construct ordinary
injective graph copies using the same concrete `E713.Ports.portLayout`.
-/
