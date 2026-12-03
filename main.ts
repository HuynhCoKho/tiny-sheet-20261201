import{readFileSync,readdirSync,mkdirSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const bad=c=>{throw '#'+c},get=v=>{if(v&&typeof v==='object')throw v.e;return v},safe=f=>{try{return f()}catch(e){if(typeof e!=='string')throw e;return{e}}};
const finite=x=>Number.isFinite(x)?x:bad('NUM!');
function number(v){v=get(v);if(v===null)return 0;if(typeof v!=='string')return +v;let m=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i.exec(v);return m?+m[1]/(m[2]?100:1):bad('VALUE!')}
function text(v){v=get(v);return v===null?'':typeof v==='boolean'?v?'TRUE':'FALSE':typeof v==='number'?String(v===0?0:+v.toPrecision(15)):v}
function truth(v){v=get(v);return typeof v==='string'?/^true$/i.test(v)?true:/^false$/i.test(v)?false:bad('VALUE!'):!!v}
function order(a,b){a=get(a);b=get(b);if(a===null)a=typeof b==='string'?'':typeof b==='boolean'?false:0;if(b===null)b=typeof a==='string'?'':typeof a==='boolean'?false:0;let r=v=>typeof v==='number'?0:typeof v==='string'?1:2,x=r(a),y=r(b);if(x!==y)return x-y;if(x===1){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0}
const key=(c,r)=>String.fromCharCode(c+64)+r,box=n=>n[0]==='r'?[n[1],n[2],n[1],n[2]]:n[0]==='g'?n.slice(1):null;
function parse(s){
 let ts=s.match(/"(?:[^"]|"")*"|\$?[a-z]\$?\d+|[a-z_][a-z_0-9.]*|\d+(?:\.\d+)?|<>|<=|>=|[^\s]/gi)||[],i=0;
 const ref=t=>{t=t.replace(/\$/g,'').toUpperCase();return[t.charCodeAt(0)-64,+t.slice(1)]};
 function atom(){let t=ts[i++];if(t==='+'||t==='-')return['u',t,atom()];if(t==='('){let n=expr(0);i++;return n}if(t[0]==='"')return['v',t.slice(1,-1).replace(/""/g,'"')];if(/^\d/.test(t))return['v',+t];t=t.toUpperCase();if(ts[i]==='('){i++;let a=[];if(ts[i]!==')'){do{a.push(expr(0))}while(ts[i++]===',');i--}i++;return['c',t,...a]}if(/^\$?[A-Z]\$?\d+$/.test(t)){let a=ref(t);if(ts[i]!==':')return['r',...a];i++;let b=ref(ts[i++]);return['g',Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]}return t==='TRUE'||t==='FALSE'?['v',t==='TRUE']:['x']}
 const p={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
 function expr(min){let a=atom();while(ts[i]==='%'){i++;a=['u','%',a]}while(p[ts[i]]>=min){let op=ts[i++];a=['b',op,a,expr(p[op]+1)]}return a}return expr(1)
}
function solve(src){
 let constants=new Map,forms=new Map,memo=new Map,graph=new Map,circle=new Set;
 for(let line of src.split(/\r?\n/)){if(!line)continue;let k=line.indexOf('\t'),id=line.slice(0,k),v=line.slice(k+1);if(v[0]==='=')forms.set(id,parse(v.slice(1)));else constants.set(id,v[0]==="'"?v.slice(1):v==='TRUE'||v==='FALSE'?v==='TRUE':/^-?\d+(\.\d+)?$/.test(v)?+v:v)}
 function each(q,f){for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)f(c,r)}
 function links(n,out){let q=box(n);if(q)each(q,(c,r)=>{let k=key(c,r);if(forms.has(k))out.add(k)});else for(let a of n.slice(1))if(Array.isArray(a))links(a,out)}
 for(let[k,n]of forms){let set=new Set;links(n,set);graph.set(k,set)}
 let seq=0,indices=new Map,low=new Map,stack=[],active=new Set;
 function visit(k){indices.set(k,seq);low.set(k,seq++);stack.push(k);active.add(k);for(let j of graph.get(k)){if(!indices.has(j)){visit(j);low.set(k,Math.min(low.get(k),low.get(j)))}else if(active.has(j))low.set(k,Math.min(low.get(k),indices.get(j)))}if(low.get(k)===indices.get(k)){let group=[],j;do{j=stack.pop();active.delete(j);group.push(j)}while(j!==k);if(group.length>1||graph.get(k).has(k))for(let j of group)circle.add(j)}}
 for(let k of forms.keys())if(!indices.has(k))visit(k);
 function cell(c,r){let k=key(c,r);if(circle.has(k))bad('CIRC!');if(!forms.has(k))return constants.has(k)?constants.get(k):null;if(!memo.has(k))memo.set(k,safe(()=>ev(forms.get(k))??0));return get(memo.get(k))}
 function values(q){let a=[];each(q,(c,r)=>a.push(safe(()=>cell(c,r))));return a}
 function find(v,a,t){let found=-1;for(let i=0;i<a.length;i++){let x=a[i];if(x===null||typeof x!==typeof v||typeof x==='object')continue;let o=order(x,v);if(!t){if(!o)return i}else{if(t>0?o>0:o<0)break;found=i}}return found<0?bad('N/A'):found}
 function ev(n){let[tag,op,a,b]=n;
  if(tag==='v')return op;if(tag==='x')bad('NAME?');if(tag==='r')return cell(op,a);if(tag==='g')bad('VALUE!');
  if(tag==='u'){let v=ev(a);return op==='+'?v:op==='%'?number(v)/100:-number(v)}
  if(tag==='b'){let x=safe(()=>ev(a)),y=safe(()=>ev(b));if(op==='&')return text(x)+text(y);if(['=','<>','<','>','<=','>='].includes(op)){let c=order(x,y);return op==='='?c===0:op==='<>'?c!==0:op==='<'?c<0:op==='>'?c>0:op==='<='?c<=0:c>=0}x=number(x);y=number(y);if(op==='/'&&y===0||op==='^'&&x===0&&y<0)bad('DIV/0!');if(op==='^'&&x===0&&y===0)bad('NUM!');return finite(op==='+'?x+y:op==='-'?x-y:op==='*'?x*y:op==='/'?x/y:Math.pow(x,y))}
  let args=n.slice(2),len=args.length,v=i=>ev(args[i]),num=i=>Math.trunc(number(v(i))),q;
  const limits={IF:[2,3],VLOOKUP:[3,4],INDEX:[2,3],MATCH:[2,3],LEFT:[1,2],RIGHT:[1,2],LEN:[1,1],DATE:[3,3],YEAR:[1,1],MONTH:[1,1],DAY:[1,1]};
  if(Object.hasOwn(limits,op)){let[l,h]=limits[op];if(len<l||len>h)bad('VALUE!')}
  else if(!['SUM','AVERAGE','MIN','MAX','COUNT','CONCAT'].includes(op))bad('NAME?');
  if(op==='IF')return truth(v(0))?v(1):len===3?v(2):false;
  if(['SUM','AVERAGE','MIN','MAX','COUNT','CONCAT'].includes(op)){let ns=[],s='',count=0;for(let arg of args){q=box(arg);for(let x of q?values(q):[safe(()=>ev(arg))]){if(op==='COUNT'){if(typeof x==='number'||!q&&x!==null&&!safe(()=>number(x)).e&&typeof x!=='object')count++;continue}if(op==='CONCAT'){s+=text(x);continue}get(x);if(!q)ns.push(number(x));else if(typeof x==='number')ns.push(x)}}if(op==='COUNT')return count;if(op==='CONCAT')return s;if(op==='MIN'||op==='MAX')return ns.length?ns.reduce((a,b)=>op==='MIN'?Math.min(a,b):Math.max(a,b)):0;let sum=ns.reduce((a,b)=>a+b,0);return finite(op==='AVERAGE'?ns.length?sum/ns.length:bad('DIV/0!'):sum)}
  if(op==='VLOOKUP'||op==='MATCH'){let x=v(0);if(x===null)bad('N/A');q=box(args[1]);if(!q)bad('VALUE!');let t=op==='MATCH'?(len===3?Math.sign(num(2)):1):num(2);if(op==='VLOOKUP'){let approx=len===4?truth(v(3)):true;if(t<1)bad('VALUE!');if(t>q[2]-q[0]+1)bad('REF!');let k=find(x,values([q[0],q[1],q[0],q[3]]),+approx);return cell(q[0]+t-1,q[1]+k)}if(q[0]!==q[2]&&q[1]!==q[3])bad('N/A');return find(x,values(q),t)+1}
  if(op==='INDEX'){q=box(args[0]);if(!q)bad('VALUE!');let r=num(1),c=len===3?num(2):1;if(len===2&&q[1]===q[3]&&q[0]!==q[2]){c=r;r=1}if(r<1||c<1)bad('VALUE!');if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)bad('REF!');return cell(q[0]+c-1,q[1]+r-1)}
  if(op==='LEN')return text(v(0)).length;
  if(op==='LEFT'||op==='RIGHT'){let s=text(v(0)),k=len===2?num(1):1;if(k<0)bad('VALUE!');return op==='LEFT'?s.slice(0,k):k?s.slice(-k):''}
  if(op==='DATE'){let y=num(0),m=num(1),d=num(2);if(y<1900||y>9999)bad('NUM!');let z=y*12+m-1,Y=Math.floor(z/12),e=Math.floor((Y-2000)/400);let s=Date.UTC(Y-e*400,z-Y*12,1)/864e5+25569+e*146097+d-1;return s<61||s>2958465?bad('NUM!'):finite(s)}
  let s=Math.floor(number(v(0)));if(s<61||s>2958465)bad('NUM!');let d=new Date((s-25569)*864e5);return op==='YEAR'?d.getUTCFullYear():op==='MONTH'?d.getUTCMonth()+1:d.getUTCDate();
 }
 return [...forms.keys()].map(k=>{let x=safe(()=>cell(k.charCodeAt(0)-64,+k.slice(1)));return k+'\t'+(x&&typeof x==='object'?x.e:typeof x==='string'?JSON.stringify(x):typeof x==='boolean'?x?'TRUE':'FALSE':String(x??0))+'\n'}).join('');
}
const input=process.env.MAKEFUN_INPUT_DIR??'/input',output=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(let id of readdirSync(input).sort()){mkdirSync(join(output,id),{recursive:true});writeFileSync(join(output,id,'values.txt'),solve(readFileSync(join(input,id,'workbook.txt'),'utf8')))}
