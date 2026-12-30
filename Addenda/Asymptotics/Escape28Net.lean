module

public import Addenda.Asymptotics.Escape28Boxes

/-!
# The integer certificate for the 83/50 radial test

The entries include the three binomial factors. The adjacent source links
this tensor to the moments of the rescaled chord density.
-/

@[expose] public section
noncomputable section
namespace Directions.BandGap.Escape28.Radial

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def net : Box :=
  (((2353050,14118300,35295750,47061000,35295750,14118300,2353050,0),
    (14118300,84709800,211774500,282366000,211774500,84709800,14118300,0),
    (35295750,211774500,529436250,705915000,529436250,211774500,35295750,0),
    (47061000,282366000,705915000,941220000,705915000,282366000,47061000,0),
    (35295750,211774500,529436250,705915000,529436250,211774500,35295750,0),
    (14118300,84709800,211774500,282366000,211774500,84709800,14118300,0),
    (2353050,14118300,35295750,47061000,35295750,14118300,2353050,0)),
   ((1389150,8334900,20837250,27783000,20837250,8334900,1389150,0),
    (8816850,47713050,106312500,124456500,80372250,26960850,3628800,0),
    (23558850,115724700,228387600,227952900,117869850,28633500,2967300,472500),
    (33849900,152466300,267170400,222906600,84501900,11623500,3364200,1890000),
    (27527850,115157700,181751850,128822400,37450350,7654500,7739550,2835000),
    (11992050,47259450,69003900,45152100,16036650,10177650,7446600,1890000),
    (2182950,8221500,11510100,7956900,4753350,4139100,2343600,472500)),
   ((-500850,-3005100,-7512750,-10017000,-7512750,-3005100,-500850,0),
    (1738800,3836700,-6898500,-31185000,-39879000,-22547700,-4857300,0),
    (11160450,34605900,17586450,-51559200,-80599050,-41296500,-5452650,945000),
    (19599300,54602100,24513300,-60234300,-72916200,-19656000,6350400,2835000),
    (16405200,37299150,5726700,-39793950,-21961800,13466250,13967100,3165750),
    (6955200,12001500,-2324700,-9298800,6747300,15422400,8353800,1606500),
    (1228500,1540350,-510300,652050,4025700,4054050,1833300,330750)),
   ((463050,2778300,6945750,9261000,6945750,2778300,463050,0),
    (3260250,14373450,22963500,13324500,-2976750,-6378750,-1927800,0),
    (7777350,24815700,20015100,-12077100,-24352650,-9355500,415800,472500),
    (9185400,19126800,-737100,-23265900,-10943100,5386500,4687200,945000),
    (5840100,5584950,-8901900,-7966350,6974100,10064250,4479300,708750),
    (1946700,-491400,-3713850,878850,5216400,4479300,1653750,236250),
    (278100,-406350,-255150,538650,1020600,708750,236250,33750)))

theorem net_good : Good net := by
  apply cutW
  exact accepted (by decide +kernel)
  apply cutR
  apply cutV
  exact accepted (by decide +kernel)
  apply cutW
  apply cutR
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutR
  apply cutV
  apply cutW
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutW
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutV
  apply cutW
  apply cutR
  apply cutV
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutR
  apply cutV
  exact accepted (by decide +kernel)
  apply cutW
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutV
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutW
  apply cutR
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutR
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  apply cutV
  exact accepted (by decide +kernel)
  apply cutW
  exact accepted (by decide +kernel)
  apply cutR
  apply cutV
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)
  exact accepted (by decide +kernel)

end Directions.BandGap.Escape28.Radial
