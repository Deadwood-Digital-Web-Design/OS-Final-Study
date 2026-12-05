(function(root){
var C={};
function esc(s){return String(s).replace(/[&<>"]/g,function(c){return{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c];});}
function fmt(n,d){if(!isFinite(n))return String(n);var a=Math.abs(n);if(a!==0&&(a>=1e18||a<1e-9))return n.toExponential(4);return n.toLocaleString("en-US",{maximumFractionDigits:d==null?6:d});}
function human(n,base){var u=base===1024?["bytes","KiB","MiB","GiB","TiB","PiB","EiB"]:["bytes","KB","MB","GB","TB","PB","EB"],i=0;while(Math.abs(n)>=base&&i<u.length-1){n/=base;i++;}return fmt(n,3)+" "+u[i];}
function secs(s){if(s<1e-6)return fmt(s*1e9,3)+" ns";if(s<1e-3)return fmt(s*1e6,3)+" µs";if(s<1)return fmt(s*1e3,3)+" ms";if(s<120)return fmt(s,3)+" s";if(s<7200)return fmt(s/60,2)+" min ("+fmt(s,1)+" s)";return fmt(s/3600,2)+" hours ("+fmt(s/60,1)+" min)";}
var NUM="(\\d[\\d,]*(?:\\.\\d+)?|\\.\\d+)";
function pn(s){return parseFloat(String(s).replace(/,/g,""));}
function find(q,re){var m=re.exec(q);return m?m:null;}
var FQ={ghz:1e9,mhz:1e6,khz:1e3,hz:1};
function getFreq(q){var m=new RegExp(NUM+"\\s*-?\\s*(ghz|mhz|khz|hz)\\b","i").exec(q);return m?pn(m[1])*FQ[m[2].toLowerCase()]:null;}
function getBits(q){var m=/(\d+)\s*-?\s*bit\b/i.exec(q);return m?+m[1]:null;}
/* ---------- unit tables ---------- */
function unitInfo(u){ // returns {bits:bool,k:power,bin:bool}
 var raw=u,l=u.toLowerCase().replace(/\s+/g,"");
 if(/^(bit|bits)$/.test(l))return{bits:true,k:0,rate:false};
 if(/^(byte|bytes|b)$/.test(l))return{bits:/^b$/.test(raw)&&false,k:0,rate:false,byte:true};
 var m=/^([kmgtpe])(i?)(b|bit|bits|bps|b\/s|bit\/s|bits\/s)$/.exec(l);
 if(!m)return null;
 var pw={k:1,m:2,g:3,t:4,p:5,e:6}[m[1]],tail=m[3],bin=m[2]==="i";
 var rate=/ps|\/s/.test(tail);
 var bits=tail==="bit"||tail==="bits"||tail==="bps"||tail==="bit/s"||tail==="bits/s";
 if(tail==="b"&&/^[KMGTPE]b$/.test(raw))bits=true;
 if(tail==="b/s"&&/^[KMGTPE]b\/s$/.test(raw))bits=true;
 return{bits:bits,k:pw,bin:bin,rate:rate};
}
function toBytes(v,u,base){var i=unitInfo(u);if(!i)return null;var f=Math.pow(i.bin?1024:base,i.k);var b=v*f;return i.bits?b/8:b;}
function fromBytes(b,u,base){var i=unitInfo(u);if(!i)return null;var f=Math.pow(i.bin?1024:base,i.k);var x=b/f;return i.bits?x*8:x;}

var LBL={d:"Standard (SI): 1 KB = 1,000 bytes",b:"Binary (IEC): 1 KiB = 1,024 bytes"};
function two(fn,title){var d=fn(1000),b=fn(1024);d.title=b.title=title;if(d.head.replace(/iB/g,"B")===b.head.replace(/iB/g,"B")){d.label="Same in both systems";return d;}d.label=LBL.d;b.label=LBL.b;d.alt=b;return d;}
function iec(u){return /^[KMGTPE]B$/i.test(u)?u.charAt(0).toUpperCase()+"iB":u;}
var UNITRE="(bits?|bytes?|[kmgtpe]i?b(?:its?|ps|\\/s)?|[kmgtpe]?bps|bps)";
/* ---------- rules ---------- */
function ruleBase(q){
 if(q.split(/\s+/).length>30)return null;
 var low=q.toLowerCase();
 var pre=/\b0([xbo])([0-9a-f]+)\b/i.exec(q);
 var mre=/\b(hexadecimal|hex|binary|octal|decimal|base\s*(?:2|8|10|16)|normal|standard|regular|numerical|denary)\b/gi,ms=[],m;
 while((m=mre.exec(q))){var w=m[1].toLowerCase().replace(/\s+/g,""),b={hexadecimal:16,hex:16,binary:2,octal:8,decimal:10,base2:2,base8:8,base10:10,base16:16,normal:10,standard:10,regular:10,numerical:10,denary:10}[w];
  var before=q.slice(Math.max(0,m.index-14),m.index).toLowerCase();
  var tgt=/\b(to|in|into|as|into the)\s+(the\s+|a\s+|its\s+)?$/.test(before)||/\b(to|in|into|as)\s+\w+\s+$/.test(before)&&(w==="numerical"||w==="normal"||w==="standard"||w==="regular");
  var last=ms[ms.length-1];
  if(last&&last.b===b&&m.index-last.end<=3){last.end=m.index+m[0].length;continue;}
  ms.push({b:b,i:m.index,end:m.index+m[0].length,t:tgt,txt:m[0]});}
 if(!pre&&!ms.length)return null;
 var src=null,tgt=null;
 ms.forEach(function(x){if(x.t&&tgt==null)tgt=x.b;else if(!x.t&&src==null)src=x.b;});
 var tok=null,base=src;
 if(pre){base={x:16,b:2,o:8}[pre[1].toLowerCase()];tok=pre[2];}
 else{
  var rest=q;ms.forEach(function(x){rest=rest.slice(0,x.i)+" ".repeat(x.end-x.i)+rest.slice(x.end);});
  var cand=[],tre=/\b[0-9a-fA-F]+\b/g,t;
  var srcb=base||10;
  while((t=tre.exec(rest))){var s=t[0],ok=true;
   if(srcb===10&&!/^\d+$/.test(s))ok=false;
   if(srcb===2&&!/^[01]+$/.test(s))ok=false;
   if(srcb===8&&!/^[0-7]+$/.test(s))ok=false;
   if(!ok)continue;
   var sc=0;if(/\d/.test(s))sc+=2;if(/[A-F]/.test(s)&&!/[a-f]/.test(s))sc+=2;if(s.length>=2)sc+=1;
   var near=ms.some(function(x){return Math.abs(t.index-x.end)<=12||Math.abs(x.i-(t.index+s.length))<=12;});if(near)sc+=1;
   if(srcb===16&&/^(a|be|bad|add|fed|dead|face|cafe|beef|deaf|fade|bed|bee|cab|dad|ace|decade)$/i.test(s)&&!/\d/.test(s)&&!/[A-F]/.test(s.replace(/[a-f]/g,function(c){return c;}))){sc-=3;}
   cand.push([sc,s]);}
  if(!cand.length)return null;
  cand.sort(function(a,b){return b[0]-a[0];});tok=cand[0][1];
  if(base==null)base=10;
 }
 var val;
 try{val=base===10?BigInt(tok):BigInt((base===16?"0x":base===2?"0b":"0o")+tok);}catch(e){return null;}
 var name={2:"binary",8:"octal",10:"decimal",16:"hexadecimal"};
 var dec=val.toString(10),hex=val.toString(16).toUpperCase(),bin=val.toString(2),oct=val.toString(8);
 var g=bin.length%4?"0".repeat(4-bin.length%4)+bin:bin;g=g.replace(/(.{4})(?=.)/g,"$1 ");
 var to=tgt!=null?tgt:(base===10?null:10);
 var map={10:dec,16:hex,2:g,8:oct};
 var lines=["Decimal: "+Number(val)==="NaN"?"":"Decimal: "+(val<1000000000000000n?Number(val).toLocaleString("en-US"):dec),"Hexadecimal: "+hex,"Binary: "+g,"Octal: "+oct];
 if(base!==10&&tok.length<=12){var parts=[],tot=0n,L=tok.length;
  for(var i=0;i<L;i++){var d=parseInt(tok[i],base),p=BigInt(L-1-i);parts.push(d+"×"+base+(p>0n?"^"+p:"^0"));}
  lines.push("Steps: "+parts.join(" + ")+" = "+dec);}
 var head=to?(name[to]+": "+(to===10?(val<1000000000000000n?Number(val).toLocaleString("en-US"):dec):map[to])):("All bases for "+dec);
 return{title:"Number base conversion: "+tok+" ("+name[base]+")",head:head,lines:lines};
}
function ruleElec(q){
 var V=null,A=null,R=null,W=null,H=null,m;
 if((m=new RegExp(NUM+"\\s*(kv|mv|volts?|v)\\b","i").exec(q))){V=pn(m[1])*({kv:1e3,mv:1e-3}[m[2].toLowerCase()]||1);}
 if((m=new RegExp(NUM+"\\s*(ma|amps?|amperes?|a)\\b","i").exec(q))){A=pn(m[1])*(m[2].toLowerCase()==="ma"?1e-3:1);}
 if((m=new RegExp(NUM+"\\s*(kohms?|k\\s*ohms?|mohms?|ohms?|Ω|kΩ)","i").exec(q))){var u=m[2].toLowerCase().replace(/\s/g,"");R=pn(m[1])*(u.charAt(0)==="k"?1e3:u.charAt(0)==="m"&&u!=="ohm"&&u!=="ohms"?1e6:1);}
 if((m=new RegExp(NUM+"\\s*(kw|kilowatts?|watts?|w)\\b","i").exec(q))){W=pn(m[1])*(/^k/i.test(m[2])?1e3:1);}
 if((m=new RegExp(NUM+"\\s*(hours?|hrs?|h)\\b","i").exec(q))){H=pn(m[1]);}
 var n=[V,A,R,W].filter(function(x){return x!=null;}).length;
 if(n<2)return null;
 var g={V:V!=null,A:A!=null,R:R!=null,W:W!=null},v=V,i=A,r=R,p=W;
 if(v!=null&&i!=null){p=v*i;r=v/i;}
 else if(v!=null&&r!=null){i=v/r;p=v*v/r;}
 else if(i!=null&&r!=null){v=i*r;p=i*i*r;}
 else if(p!=null&&v!=null){i=p/v;r=v*v/p;}
 else if(p!=null&&i!=null){v=p/i;r=p/(i*i);}
 else if(p!=null&&r!=null){v=Math.sqrt(p*r);i=Math.sqrt(p/r);}
 var low=q.toLowerCase(),want=null;
 if(/watt|power|using|draw|consum/.test(low)&&!g.W)want="W";
 else if(/amp|current/.test(low)&&!g.A)want="A";
 else if(/volt/.test(low)&&!g.V&&!/how many volts|what.*volt/.test(low)===false)want="V";
 else if(/resist|ohm/.test(low)&&!g.R)want="R";
 if(!want)want=!g.W?"W":!g.A?"A":!g.V?"V":"R";
 var val={V:v,A:i,R:r,W:p},lab={V:["Volts","V"],A:["Amps","A"],R:["Resistance","Ω"],W:["Power","W"]};
 var head=lab[want][0]+": "+fmt(val[want],4)+" "+lab[want][1];
 var lines=["Volts: "+fmt(v,4)+" V","Current: "+fmt(i,4)+" A","Resistance: "+fmt(r,4)+" Ω","Power: "+fmt(p,4)+" W"];
 if(H!=null)lines.push("Energy over "+fmt(H)+" h: "+fmt(p*H/1000,4)+" kWh");
 lines.push("Formulas: P = V × I, V = I × R, P = V² / R = I² × R");
 return{title:"Electrical (Ohm's law and power)",head:head,lines:lines};
}
function ruleBus(q){
 var f=getFreq(q),b=getBits(q);
 if(f==null||b==null)return null;
 if(!/bus|transfer|bandwidth|throughput|per second|per sec|bytes|data rate/i.test(q))return null;
 if(/address/i.test(q)&&!/data bus|transfer|bandwidth|per second/i.test(q))return null;
 var t=/\b(ddr|double data|dual.?edge)\b/i.test(q)?2:/quad/i.test(q)?4:1;
 var bytes=f*b/8*t;
 return two(function(base){return{head:human(bytes,base)+"/s",lines:[fmt(f)+" Hz × "+b+" bits ÷ 8 = "+fmt(f*b/8)+" bytes per transfer"+(t>1?" × "+t+" transfers per clock":""),fmt(bytes,0)+" bytes per second = "+human(bytes,base)+"/s","Formula: bytes/s = clock (Hz) × bus width (bits) ÷ 8"]};},"Bus transfer rate");
}
function ruleAddr(q){
 var low=q.toLowerCase();
 var m=/(\d+)\s*-?\s*(bit|lines?|wires?)/i.exec(q);
 var sz=new RegExp(NUM+"\\s*"+UNITRE,"i").exec(q);
 if(/how many (address )?(bits|lines|wires)|how many.*address (lines|bits)|bits needed|address lines/.test(low)&&sz&&/address|memory|ram|addressable/.test(low)&&!(m&&/address/.test(low)&&!/how many/.test(low))){
  var i0=unitInfo(sz[2]);var by1=toBytes(pn(sz[1]),sz[2],1000),by2=toBytes(pn(sz[1]),sz[2],1024);
  if(by1&&by2&&by1>=1){
   var n1=Math.ceil(Math.log2(by1)),n2=Math.ceil(Math.log2(by2));
   var mk=function(base){var by=base===1000?by1:by2,n=base===1000?n1:n2;return{head:n+" address lines",lines:[fmt(pn(sz[1]))+" "+(base===1000?sz[2]:iec(sz[2]))+" = "+fmt(by,0)+" bytes","Smallest n where 2ⁿ ≥ "+fmt(by,0)+" is n = "+n]};};
   var r=two(mk,"Address lines needed");if(n1===n2){r.alt=null;r.label="Same answer in both systems";}return r;}}
 if(m&&/address/.test(low)&&/(memory|ram|addressable|bytes|how much|how many|space|locations|max)/.test(low)){
  var n=+m[1];var big=2n**BigInt(n);
  return two(function(base){return{head:human(Number(big),base)+" of addressable memory",lines:["2^"+n+" = "+big.toLocaleString("en-US")+" addresses (1 byte each)","Formula: addressable bytes = 2 ^ (address bits)"]};},"Address space");}
 return null;
}
function ruleBits(q){
 var low=q.toLowerCase(),m=/(\d+)\s*-?\s*bits?\b/i.exec(q);
 if(m&&/(how many|number of).*(values|combinations|colors|colours|states|numbers|possibilit|different|patterns)|largest|maximum|biggest|range|highest|max value|smallest|lowest/.test(low)&&!/address|bus/.test(low)){
  var n=+m[1],tot=2n**BigInt(n),L=function(x){return x.toLocaleString("en-US");};
  var cnt=L(tot)+" different values (2^"+n+")";
  if(/largest|maximum|biggest|range|highest|max value|smallest|lowest/.test(low)){
   var u={title:n+" bits",label:"Unsigned (0 and up)",head:"0 to "+L(tot-1n),lines:[cnt,"Largest unsigned value: 2^"+n+" − 1 = "+L(tot-1n)]};
   u.alt={title:n+" bits",label:"Signed (two's complement)",head:L(-(tot/2n))+" to "+L(tot/2n-1n),lines:[cnt,"Range: −2^"+(n-1)+" to 2^"+(n-1)+" − 1"]};
   return u;}
  return{title:n+" bits",head:L(tot)+" different values",lines:["Unsigned range: 0 to "+L(tot-1n),"Signed (two's complement): "+L(-(tot/2n))+" to "+L(tot/2n-1n),"Formula: values = 2 ^ bits"]};}
 var k=/(?:bits?|how many bits).*?\b(\d[\d,]*)\s*(?:different\s+)?(values|colors|colours|states|numbers|options|items)/i.exec(q);
 if(k&&/how many bits|bits (are )?(needed|required)|bits to (represent|store)/.test(low)){var N=pn(k[1]);var n3=Math.ceil(Math.log2(N));return{title:"Bits needed",head:n3+" bits",lines:["Smallest n where 2ⁿ ≥ "+fmt(N,0)+" is n = "+n3]};}
 return null;
}
function ruleRaid(q){
 var m=/raid\s*-?\s*(0|1|5|6|10)\b/i.exec(q);if(!m)return null;
 var d=new RegExp(NUM+"\\s*(?:x\\s*)?(?:disks?|drives?|hdds?|ssds?)","i").exec(q)||/(?:with|using)\s+(\d+)\s*(?:x\s*)?(?:\d[\d.]*\s*(?:tb|gb))/i.exec(q);
 var s=new RegExp(NUM+"\\s*(tb|gb|mb)\\b","i").exec(q);
 if(!d||!s)return null;
 var n=pn(d[1]),sz=pn(s[1]),u=s[2].toUpperCase(),lvl=+m[1],cap,tol,note;
 if(lvl===0){cap=n*sz;tol="none";note="striping, no redundancy";}
 else if(lvl===1){cap=sz;tol="all but one disk";note="mirroring";}
 else if(lvl===5){if(n<3)return null;cap=(n-1)*sz;tol="1 disk";note="striping with single parity (min 3 disks)";}
 else if(lvl===6){if(n<4)return null;cap=(n-2)*sz;tol="2 disks";note="striping with double parity (min 4 disks)";}
 else{if(n<4)return null;cap=n/2*sz;tol="1 disk per mirror pair";note="striped mirrors (min 4 disks)";}
 return{title:"RAID "+lvl+" capacity",head:fmt(cap)+" "+u+" usable",lines:[n+" disks × "+fmt(sz)+" "+u+" ("+note+")","Total raw: "+fmt(n*sz)+" "+u,"Fault tolerance: "+tol]};
}
function ruleTransfer(q){
 if(!/how long|time|transfer|download|copy|upload|take/i.test(q))return null;
 var re=new RegExp(NUM+"\\s*"+UNITRE+"(?![a-z])","gi"),m,items=[];
 while((m=re.exec(q))){var i=unitInfo(m[2]);if(i)items.push({v:pn(m[1]),u:m[2],i:i});}
 var size=items.filter(function(x){return !x.i.rate;})[0],rate=items.filter(function(x){return x.i.rate;})[0];
 if(!size||!rate)return null;
 if(!toBytes(size.v,size.u,1000)||!toBytes(rate.v,rate.u,1000))return null;
 return two(function(base){var by=toBytes(size.v,size.u,base),bp=toBytes(rate.v,rate.u,base);var su=base===1000?size.u:iec(size.u),ru=base===1000?rate.u:iec(rate.u);return{head:secs(by/bp),lines:[fmt(size.v)+" "+su+" = "+fmt(by,0)+" bytes","Rate: "+fmt(rate.v)+" "+ru+" = "+fmt(bp,0)+" bytes/s","Time = size ÷ rate"]};},"Transfer time");
}
function ruleConv(q){
 var re=new RegExp(NUM+"\\s*"+UNITRE+"\\s*(?:=|to|in|into|as|equals?|is how many|->|→)\\s*(?:how many\\s*)?"+UNITRE+"\\b","i");
 var m=re.exec(q);
 if(!m){var m2=new RegExp("how many\\s*"+UNITRE+"\\s*(?:are |is |in |there in )?(?:in |there in )?(?:a |an )?"+NUM+"?\\s*"+UNITRE,"i").exec(q);
  if(!m2)return null;
  var v1=m2[2]?pn(m2[2]):1;m=[null,v1,m2[3],m2[1]];}
 var v=pn(m[1]),fu=m[2],tu=m[3];
 var fi=unitInfo(fu),ti=unitInfo(tu);if(!fi||!ti)return null;
 var mk=function(base){var by=toBytes(v,fu,base),x=fromBytes(by,tu,base);var bi=base===1024;var fl=bi?iec(fu):fu,tl=bi?iec(tu):tu;
  return{head:fmt(x)+" "+tl,lines:[fmt(v)+" "+fl+" = "+fmt(x)+" "+tl,"In bytes: "+fmt(by,0),"Remember: 8 bits = 1 byte. Lowercase b means bits, uppercase B means bytes."]};};
 var single=(fi.k===0&&ti.k===0)||((fi.bin||fi.k===0)&&(ti.bin||ti.k===0));
 if(single){var r=mk(1024);r.title="Unit conversion";return r;}
 return two(mk,"Unit conversion");
}
function ruleClock(q){
 var f=getFreq(q);if(f==null)return null;
 var low=q.toLowerCase(),lines=[];
 var ins=new RegExp(NUM+"\\s*(billion|million|thousand|k|m|b)?\\s*instructions","i").exec(q);
 var cpi=/cpi\s*(?:of|is|=|:)?\s*(\d+\.?\d*)|(\d+\.?\d*)\s*cycles?\s*per\s*instruction/i.exec(q);
 if(ins&&cpi){var N=pn(ins[1])*({billion:1e9,b:1e9,million:1e6,m:1e6,thousand:1e3,k:1e3}[(ins[2]||"").toLowerCase()]||1),c=parseFloat(cpi[1]||cpi[2]);
  var t=N*c/f;return{title:"CPU execution time",head:secs(t),lines:[fmt(N,0)+" instructions × "+fmt(c)+" cycles each = "+fmt(N*c,0)+" cycles","Clock: "+fmt(f)+" Hz, cycle time "+secs(1/f),"Instructions per second: "+fmt(f/c,0),"Formula: time = instructions × CPI ÷ clock rate"]};}
 if(/cycle time|clock period|period|how long.*cycle|time.*cycle|seconds per cycle|per clock/.test(low))
  return{title:"Clock cycle time",head:secs(1/f),lines:["1 ÷ "+fmt(f)+" Hz = "+(1/f).toExponential(4)+" s","Formula: cycle time = 1 ÷ frequency"]};
 return null;
}

var BADW={a:1,an:1,the:1,this:1,that:1,named:1,called:1,windows:1,remote:1,which:1,its:1,our:1,your:1,my:1,each:1};
function getServer(q){
 var m=/\bserver\s+(?:named\s+|called\s+)?["']?([A-Za-z0-9_.$-]+)/i.exec(q);
 if(m&&!BADW[m[1].toLowerCase()])return m[1];
 m=/\b(?:on|from|at)\s+(?:the\s+)?([A-Za-z0-9_.$-]+)\s+server\b/i.exec(q);
 if(m&&!BADW[m[1].toLowerCase()])return m[1];
 m=/\b(?:computer|host|pc|machine)\s+(?:named\s+|called\s+)?["']?([A-Za-z0-9_.$-]+)/i.exec(q);
 if(m&&!BADW[m[1].toLowerCase()])return m[1];
 return null;}
function getFolder(q){
 var m=/(?:folder|share|directory)\s+(?:(?:named|called|name)\s+)?["']?([A-Za-z0-9_.$ -]+?)["']?(?=\s+(?:on|from|in|at|of|located|that|which|using|with|and|so|to)\b|[?.,;:]|$)/i.exec(q);
 if(m&&!BADW[m[1].toLowerCase()])return m[1].trim();return null;}
function getDrive(q){
 var m=/\bdrive(?:\s+letter)?\s+["']?([A-Za-z])(?::|\b)(?!\w)/i.exec(q)||/\bletter\s+["']?([A-Za-z])\b/i.exec(q)||/\b([B-Zb-z]|A)\s+drive\b/.exec(q)||/\b([A-Za-z]):(?![\\\/\w])/.exec(q);
 return m?m[1].toUpperCase():null;}
function getFile(q){var m=/\b([\w-]+\.(?:xlsx?|docx?|txt|pdf|pptx?|csv|exe|bat|ps1|sh|conf|jpg|png|zip|log|ini|dll|sys))\b/i.exec(q);return m?m[1]:null;}
function rulePath(q){
 var low=q.toLowerCase(),sv=getServer(q),fo=getFolder(q),dr=getDrive(q),fi=getFile(q);
 if(sv&&fo&&dr&&/\bmap|mapping|mapped|net use|connect|assign|drive letter/.test(low)){
  var cmd="net use "+dr+": \\\\"+sv+"\\"+fo;
  return{title:"Map a network drive",head:cmd,lines:["Syntax: net use <drive letter>: \\\\<server>\\<shared folder>","Drive "+dr+": now points to the shared folder "+fo+" on server "+sv,"UNC path of the share: \\\\"+sv+"\\"+fo,(fi?"A file in it: "+dr+":\\"+fi+"  or  \\\\"+sv+"\\"+fo+"\\"+fi:"")].filter(Boolean)};}
 if(sv&&fo&&(fi||/path|specif|unc|reach|browse|remote|access|address|locat/.test(low))&&!/\bmap|mapping|mapped|net use/.test(low)){
  var p="\\\\"+sv+"\\"+fo+(fi?"\\"+fi:"");
  return{title:"UNC path (network path)",head:p,lines:["Syntax: \\\\<server>\\<shared folder>\\<file>","To map it to a drive: net use X: \\\\"+sv+"\\"+fo]};}
 if(dr&&(fo||fi)&&!sv&&/path|specif|file|folder|locat/.test(low)){
  var lp=dr+":\\"+(fo?fo+"\\":"")+(fi||"");
  return{title:"Local Windows path",head:lp,lines:["Syntax: <drive>:\\<folder>\\<file>","Windows uses backslashes (\\); Linux uses forward slashes (/)"]};}
 if(/\b(creates?|created|making|makes?|make|new|adds?)\b.*\b(folder|directory)\b/.test(low)&&/linux|unix|terminal|command|shell|bash/.test(low)){
  var nm=/(?:named|called)\s+["']?([A-Za-z0-9_.-]+)/i.exec(q);return{title:"Linux: create a folder",head:"mkdir "+(nm?nm[1]:"foldername"),lines:["mkdir makes a directory; cd changes into it; ls lists contents"]};}
 if(/\bformat\b/.test(low)&&dr&&/ntfs|fat32|exfat|refs/.test(low)){
  var fs=/(ntfs|fat32|exfat|refs)/i.exec(q)[1].toUpperCase(),qk=/quick|\/q|skip|don'?t want a detailed|without (a )?(detailed|full)/.test(low);
  return{title:"Windows format command",head:"format "+dr+": /fs:"+fs+(qk?" /q":""),lines:["/fs: picks the file system; /q does a quick format (skips the detailed disk check)"]};}
 return null;}
var RULES=[rulePath,ruleBase,ruleElec,ruleRaid,ruleTransfer,ruleBus,ruleAddr,ruleBits,ruleClock,ruleConv];
C.ask=function(q){q=(q||"").trim();if(q.length<3)return null;for(var i=0;i<RULES.length;i++){try{var r=RULES[i](q);if(r)return r;}catch(e){}}return null;};
C.render=function(r,cls){var h="";var list=[r];if(r.alt)list.push(r.alt);list.forEach(function(x){h+='<div class="card calc '+(cls||"")+'"><span class="tag qa">Calculator</span>'+(x.label?'<span class="tag">'+esc(x.label)+'</span>':"")+'<span class="src">'+esc(r.title)+'</span><div class="aa">'+esc(x.head)+'</div><div class="steps">'+x.lines.map(function(l){return "<div>"+esc(l)+"</div>";}).join("")+'</div></div>';});return h;};
/* ---------- tool cards ---------- */
var TOOLS=[
{t:"Number base converter",d:"Hex, decimal, binary, octal",f:[["val","Number","FF","text"],["from","Is in",[["16","Hexadecimal"],["10","Decimal"],["2","Binary"],["8","Octal"]]]],
 run:function(v){var b=+v.from,s=String(v.val).trim().replace(/^0[xbo]/i,"").replace(/\s+/g,"");var ok={16:/^[0-9a-f]+$/i,10:/^\d+$/,2:/^[01]+$/,8:/^[0-7]+$/}[b];if(!s||!ok.test(s))return{head:"Enter a valid "+({16:"hex",10:"decimal",2:"binary",8:"octal"}[b])+" number",lines:[]};
  var n=BigInt(b===10?s:(b===16?"0x":b===2?"0b":"0o")+s),bin=n.toString(2);var g=bin.length%4?"0".repeat(4-bin.length%4)+bin:bin;g=g.replace(/(.{4})(?=.)/g,"$1 ");
  return{head:"Decimal: "+n.toLocaleString("en-US"),lines:["Hexadecimal: "+n.toString(16).toUpperCase(),"Binary: "+g,"Octal: "+n.toString(8)]};}},
{t:"Bus transfer rate",d:"Clock speed × bus width",f:[["hz","Clock speed",2,"number"],["hu","Unit",[["1e9","GHz"],["1e6","MHz"],["1e3","kHz"],["1","Hz"]]],["bits","Bus width (bits)",64,"number"],["tpc","Transfers per clock",[["1","1 (normal)"],["2","2 (DDR)"],["4","4 (quad)"]]]],
 run:function(v){var by=v.hz*v.hu*v.bits/8*v.tpc;if(!isFinite(by))return{head:"Fill in the numbers",lines:[]};return two(function(base){return{head:human(by,base)+"/s",lines:[fmt(by,0)+" bytes per second","bytes/s = clock × bits ÷ 8 × transfers per clock"]};});}},
{t:"Power: volts, amps, ohms, watts",d:"Fill in any two",f:[["V","Volts (V)",120,"number"],["A","Amps (A)",10,"number"],["R","Ohms (Ω)","","number"],["W","Watts (W)","","number"],["H","Hours (optional)","","number"]],
 run:function(v){var r=C.ask([v.V!==""?v.V+" volts":"",v.A!==""?v.A+" amps":"",v.R!==""?v.R+" ohms":"",v.W!==""?v.W+" watts":"",v.H!==""?v.H+" hours":""].join(" "));return r?{head:r.head,lines:r.lines}:{head:"Fill in any two of V, A, Ω, W",lines:[]};}},
{t:"Path and command builder",d:"net use, UNC and local paths",f:[["dr","Drive letter","W","text"],["sv","Server","Finance","text"],["fo","Shared folder","Accounting","text"],["fi","File (optional)","salaries.xls","text"]],
 run:function(v){var dr=String(v.dr||"").replace(/[^A-Za-z]/g,"").charAt(0).toUpperCase(),sv=String(v.sv||"").trim(),fo=String(v.fo||"").trim(),fi=String(v.fi||"").trim(),l=[];
  if(sv&&fo){l.push("UNC path: \\\\"+sv+"\\"+fo+(fi?"\\"+fi:""));if(dr)l.push("Mapped drive path: "+dr+":\\"+(fi||""));}
  if(dr&&fo)l.push("Local path: "+dr+":\\"+fo+(fi?"\\"+fi:""));
  return{head:(sv&&fo&&dr)?"net use "+dr+": \\\\"+sv+"\\"+fo:"Fill in the fields",lines:l};}},
{t:"Data size converter",d:"bits, bytes, KB, MB, GB, TB",f:[["val","Amount",5,"number"],["u","Unit",[["GB","GB"],["MB","MB"],["KB","KB"],["TB","TB"],["bytes","bytes"],["bits","bits"],["Kb","Kb (kilobits)"],["Mb","Mb (megabits)"],["Gb","Gb (gigabits)"]]]],
 run:function(v){if(toBytes(+v.val,v.u,1000)==null||isNaN(+v.val))return{head:"Enter an amount",lines:[]};
  var one=unitInfo(v.u).k===0;
  return two(function(base){var by=toBytes(+v.val,v.u,base),nm=["bytes","KB","MB","GB","TB"].map(function(u){return[u,base===1024?iec(u):u];});
   return{head:fmt(by,0)+" bytes",lines:[nm.map(function(p){return p[1]+": "+fmt(fromBytes(by,p[0],base));}).join("   "),"bits: "+fmt(by*8,0)]};});}},
{t:"Address space",d:"Address bits ↔ memory",f:[["n","Address bits",32,"number"],["sz","Or memory size",4,"number"],["su","Unit",[["GB","GB"],["MB","MB"],["KB","KB"],["TB","TB"],["bytes","bytes"]]]],
 run:function(v){if(!(v.n!==""&&+v.n>=0)&&v.sz==="")return{head:"Enter address bits",lines:[]};
  return two(function(base){var l=[],h="";if(v.n!==""&&+v.n>=0){var big=2n**BigInt(Math.floor(+v.n));h=human(Number(big),base)+" addressable";l.push("2^"+v.n+" = "+big.toLocaleString("en-US")+" bytes");}
   if(v.sz!==""){var by=toBytes(+v.sz,v.su,base);if(by>=1)l.push(fmt(v.sz)+" "+(base===1024?iec(v.su):v.su)+" needs "+Math.ceil(Math.log2(by))+" address bits");}
   return{head:h||"Address bits",lines:l};});}},
{t:"Bits and values",d:"Unsigned vs signed ranges",f:[["n","Bits",8,"number"],["N","Or number of values to store",256,"number"]],
 run:function(v){if(!(v.n!==""&&+v.n>=1)&&!(v.N!==""&&+v.N>=1))return{head:"Enter bits",lines:[]};
  var l=[],r;if(v.N!==""&&+v.N>=1)l.push("To store "+fmt(+v.N,0)+" values you need "+Math.ceil(Math.log2(+v.N))+" bits");
  if(v.n!==""&&+v.n>=1){var t=2n**BigInt(Math.floor(+v.n)),L=function(x){return x.toLocaleString("en-US");};
   r={label:"Unsigned (0 and up)",head:"0 to "+L(t-1n),lines:[L(t)+" values"].concat(l),alt:{label:"Signed (two's complement)",head:L(-(t/2n))+" to "+L(t/2n-1n),lines:[L(t)+" values"]}};return r;}
  return{head:l[0],lines:[]};}},
{t:"Clock cycles and CPU time",d:"Cycle time, execution time",f:[["f","Clock speed",3,"number"],["fu","Unit",[["1e9","GHz"],["1e6","MHz"],["1e3","kHz"]]],["ins","Instructions (optional)","","number"],["cpi","Cycles per instruction","1","number"]],
 run:function(v){var f=v.f*v.fu;if(!(f>0))return{head:"Enter a clock speed",lines:[]};var l=["Instructions per second at CPI "+fmt(+v.cpi||1)+": "+fmt(f/(+v.cpi||1),0)];if(v.ins!==""&&+v.ins>0)l.push("Execution time for "+fmt(+v.ins,0)+" instructions: "+secs(v.ins*(+v.cpi||1)/f));return{head:"Cycle time: "+secs(1/f),lines:l};}},
{t:"Transfer time",d:"How long to copy a file",f:[["s","File size",5,"number"],["su","Unit",[["GB","GB"],["MB","MB"],["KB","KB"],["TB","TB"]]],["r","Speed",100,"number"],["ru","Speed unit",[["MB/s","MB/s"],["Mbps","Mbps (megabits/s)"],["Gbps","Gbps"],["GB/s","GB/s"],["KB/s","KB/s"]]]],
 run:function(v){if(!toBytes(+v.s,v.su,1000)||!toBytes(+v.r,v.ru,1000))return{head:"Fill in the numbers",lines:[]};
  return two(function(base){var by=toBytes(+v.s,v.su,base),bp=toBytes(+v.r,v.ru,base);return{head:secs(by/bp),lines:[fmt(by,0)+" bytes ÷ "+fmt(bp,0)+" bytes/s","Lowercase b in Mbps means bits."]};});}},
{t:"RAID capacity",d:"Usable space by level",f:[["lvl","RAID level",[["5","RAID 5"],["0","RAID 0"],["1","RAID 1"],["6","RAID 6"],["10","RAID 10"]]],["n","Number of disks",4,"number"],["sz","Size of each disk (GB)",1000,"number"]],
 run:function(v){var r=ruleRaid("raid "+v.lvl+" with "+v.n+" disks of "+v.sz+" GB");return r?{head:r.head,lines:r.lines}:{head:"RAID "+v.lvl+" needs more disks (5: 3+, 6: 4+, 10: 4+)",lines:[]};}}
];
C.mount=function(el){
 var h="";
 TOOLS.forEach(function(T,ti){h+='<details class="tool" data-ti="'+ti+'"'+(ti===0?" open":"")+'><summary><b>'+esc(T.t)+'</b> <span class="src">'+esc(T.d)+'</span></summary><div class="tf">';
  T.f.forEach(function(f){h+='<label>'+esc(f[1])+(Array.isArray(f[2])?'<select data-k="'+f[0]+'">'+f[2].map(function(o){return'<option value="'+esc(o[0])+'">'+esc(o[1])+'</option>';}).join("")+'</select>':'<input data-k="'+f[0]+'" type="'+(f[3]==="number"?"text":"text")+'" inputmode="'+(f[3]==="number"?"decimal":"text")+'" value="'+esc(f[2])+'">')+'</label>';});
  h+='</div><div class="tout"></div></details>';});
 el.innerHTML=h;
 function runOne(d){var T=TOOLS[+d.dataset.ti],v={};[].forEach.call(d.querySelectorAll("[data-k]"),function(x){v[x.dataset.k]=x.value;});
  var nums={};T.f.forEach(function(f){if(f[3]==="number"||(Array.isArray(f[2])&&/^[\d.e+]+$/i.test(f[2][0][0])&&!isNaN(+f[2][0][0]))){var raw=String(v[f[0]]).replace(/,/g,"").trim();v[f[0]]=raw===""?"":(isNaN(+raw)?NaN:+raw);}});
  var r;try{r=T.run(v);}catch(e){r={head:"Check your inputs",lines:[]};}
  function blk(x){return(x.label?'<div class="lbl">'+esc(x.label)+'</div>':"")+'<div class="aa">'+esc(x.head)+'</div>'+x.lines.map(function(l){return'<div class="steps">'+esc(l)+'</div>';}).join("");}
  d.querySelector(".tout").innerHTML=blk(r)+(r.alt?blk(r.alt):"");}
 el.addEventListener("input",function(e){var d=e.target.closest(".tool");if(d)runOne(d);});
 el.addEventListener("change",function(e){var d=e.target.closest(".tool");if(d)runOne(d);});
 [].forEach.call(el.querySelectorAll(".tool"),runOne);
};
root.CALC=C;if(typeof module!=="undefined")module.exports=C;
})(typeof window!=="undefined"?window:globalThis);
