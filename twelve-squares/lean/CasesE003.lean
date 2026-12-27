import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 3702286483662911 3757433308264546 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 3757433308264546 3812472424224379 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 3702286483662911 3812472424224379 := .cut 3757433308264546 fragment7 fragment8
private theorem fragment10 : CheckedE 3812472424224379 3867511540184212 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 3867511540184212 3922819401827442 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 3812472424224379 3922819401827442 := .cut 3867511540184212 fragment10 fragment11
private theorem fragment13 : CheckedE 3702286483662911 3922819401827442 := .cut 3812472424224379 fragment9 fragment12
private theorem fragment14 : CheckedE 3922819401827442 3977938222927946 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 3977938222927946 4030877051592345 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 3922819401827442 4030877051592345 := .cut 3977938222927946 fragment14 fragment15
private theorem fragment17 : CheckedE 4030877051592345 4080817391914423 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 4080817391914423 4128441163715700 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 4128441163715700 4173507018086242 := .leaf (by decide +kernel)
private theorem fragment20 : CheckedE 4080817391914423 4173507018086242 := .cut 4128441163715700 fragment18 fragment19
private theorem fragment21 : CheckedE 4030877051592345 4173507018086242 := .cut 4080817391914423 fragment17 fragment20
private theorem fragment22 : CheckedE 3922819401827442 4173507018086242 := .cut 4030877051592345 fragment16 fragment21
private theorem fragment23 : CheckedE 3702286483662911 4173507018086242 := .cut 3922819401827442 fragment13 fragment22
private theorem fragment24 : CheckedE 4173507018086242 4216130338357598 := .leaf (by decide +kernel)
private theorem fragment25 : CheckedE 4216130338357598 4256422695801614 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 4173507018086242 4256422695801614 := .cut 4216130338357598 fragment24 fragment25
private theorem fragment27 : CheckedE 4256422695801614 4294491890945251 := .leaf (by decide +kernel)
private theorem fragment28 : CheckedE 4294491890945251 4330460588505276 := .leaf (by decide +kernel)
private theorem fragment29 : CheckedE 4256422695801614 4330460588505276 := .cut 4294491890945251 fragment27 fragment28
private theorem fragment30 : CheckedE 4173507018086242 4330460588505276 := .cut 4256422695801614 fragment26 fragment29
private theorem fragment31 : CheckedE 4330460588505276 4364462247917485 := .leaf (by decide +kernel)
private theorem fragment32 : CheckedE 4364462247917485 4396587839207827 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 4330460588505276 4396587839207827 := .cut 4364462247917485 fragment31 fragment32
private theorem fragment34 : CheckedE 4396587839207827 4426956562224477 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 4426956562224477 4455649667223117 := .leaf (by decide +kernel)
private theorem fragment36 : CheckedE 4455649667223117 4482731587126617 := .leaf (by decide +kernel)
private theorem fragment37 : CheckedE 4426956562224477 4482731587126617 := .cut 4455649667223117 fragment35 fragment36
private theorem fragment38 : CheckedE 4396587839207827 4482731587126617 := .cut 4426956562224477 fragment34 fragment37
private theorem fragment39 : CheckedE 4330460588505276 4482731587126617 := .cut 4396587839207827 fragment33 fragment38
private theorem fragment40 : CheckedE 4173507018086242 4482731587126617 := .cut 4330460588505276 fragment30 fragment39
private theorem fragment41 : CheckedE 3702286483662911 4482731587126617 := .cut 4173507018086242 fragment23 fragment40
private theorem fragment42 : CheckedE 4482731587126617 4508213452192068 := .leaf (by decide +kernel)
private theorem fragment43 : CheckedE 4508213452192068 4532662604952618 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 4482731587126617 4532662604952618 := .cut 4508213452192068 fragment42 fragment43
private theorem fragment45 : CheckedE 4532662604952618 4555798570797316 := .leaf (by decide +kernel)
private theorem fragment46 : CheckedE 4555798570797316 4577703179084848 := .leaf (by decide +kernel)
private theorem fragment47 : CheckedE 4532662604952618 4577703179084848 := .cut 4555798570797316 fragment45 fragment46
private theorem fragment48 : CheckedE 4482731587126617 4577703179084848 := .cut 4532662604952618 fragment44 fragment47
private theorem fragment49 : CheckedE 4577703179084848 4598441965935200 := .leaf (by decide +kernel)
private theorem fragment50 : CheckedE 4598441965935200 4618066853101206 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 4577703179084848 4618066853101206 := .cut 4598441965935200 fragment49 fragment50
private theorem fragment52 : CheckedE 4618066853101206 4636647251643629 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 4636647251643629 4654238752021438 := .leaf (by decide +kernel)
private theorem fragment54 : CheckedE 4654238752021438 4670876806822127 := .leaf (by decide +kernel)
private theorem fragment55 : CheckedE 4636647251643629 4670876806822127 := .cut 4654238752021438 fragment53 fragment54
private theorem fragment56 : CheckedE 4618066853101206 4670876806822127 := .cut 4636647251643629 fragment52 fragment55
private theorem fragment57 : CheckedE 4577703179084848 4670876806822127 := .cut 4618066853101206 fragment51 fragment56
private theorem fragment58 : CheckedE 4482731587126617 4670876806822127 := .cut 4577703179084848 fragment48 fragment57
private theorem fragment59 : CheckedE 4670876806822127 4686572471800119 := .leaf (by decide +kernel)
private theorem fragment60 : CheckedE 4686572471800119 4701080232446280 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 4670876806822127 4701080232446280 := .cut 4686572471800119 fragment59 fragment60
private theorem fragment62 : CheckedE 4701080232446280 4715552573754924 := .leaf (by decide +kernel)
private theorem fragment63 : CheckedE 4715552573754924 4729275858335677 := .leaf (by decide +kernel)
private theorem fragment64 : CheckedE 4701080232446280 4729275858335677 := .cut 4715552573754924 fragment62 fragment63
private theorem fragment65 : CheckedE 4670876806822127 4729275858335677 := .cut 4701080232446280 fragment61 fragment64
private theorem fragment66 : CheckedE 4729275858335677 4742288855726213 := .leaf (by decide +kernel)
private theorem fragment67 : CheckedE 4742288855726213 4754628328837745 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 4729275858335677 4754628328837745 := .cut 4742288855726213 fragment66 fragment67
private theorem fragment69 : CheckedE 4754628328837745 4766323112680265 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 4766323112680265 4777395469062415 := .leaf (by decide +kernel)
private theorem fragment71 : CheckedE 4777395469062415 4787856899530900 := .leaf (by decide +kernel)
private theorem fragment72 : CheckedE 4766323112680265 4787856899530900 := .cut 4777395469062415 fragment70 fragment71
private theorem fragment73 : CheckedE 4754628328837745 4787856899530900 := .cut 4766323112680265 fragment69 fragment72
private theorem fragment74 : CheckedE 4729275858335677 4787856899530900 := .cut 4754628328837745 fragment68 fragment73
private theorem fragment75 : CheckedE 4670876806822127 4787856899530900 := .cut 4729275858335677 fragment65 fragment74
private theorem fragment76 : CheckedE 4482731587126617 4787856899530900 := .cut 4670876806822127 fragment58 fragment75
theorem treeE3_1 : CheckedE 3702286483662911 4787856899530900 := .cut 4482731587126617 fragment41 fragment76

end Twelve.Ang
